"""Compile repository sources in dependency order and record the exact kernel output."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import sys
import tempfile


STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def proof_errors(source, output):
    issues = []
    for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", "\n".join(output)):
        names = {s.strip() for s in group.split(",") if s.strip()}
        extra = names - STANDARD_AXIOMS
        if extra:
            issues.append("Additional axiom dependencies: " + ", ".join(sorted(extra)))
    if any("declaration uses 'sorry'" in line or "sorryAx" in line for line in output):
        issues.append("Missing Lean proof")
    if re.search(r"^\s*(?:(?:private|public|protected|noncomputable|unsafe)\s+)*axiom\s",
                 source.read_text(encoding="utf-8"), re.M):
        issues.append("Local axiom declaration")
    return issues


def call(command, cwd, env=None):
    run = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    return run.returncode, run.stdout.splitlines()


def main():
    root = Path(__file__).resolve().parents[1]
    source_dir = root / "lean"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cwd", type=Path, default=source_dir,
                        help="directory with the project's pinned Lake/mathlib environment")
    parser.add_argument("--json", type=Path)
    parser.add_argument("--jobs", type=int, default=2, help="parallel independent Lean processes")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    lock = json.loads((source_dir / "lake-manifest.json").read_text(encoding="utf-8"))
    expected = next(pkg["rev"] for pkg in lock["packages"] if pkg["name"] == "mathlib")
    result, version = call([args.lake, "env", "lean", "--version"], args.cwd)
    if result or not any("version 4.24.0," in line for line in version):
        sys.exit("Lean 4.24.0 required. " + " ".join(version))
    probe = [args.lake, "env", sys.executable, "-c",
             "import json, os, shutil; print(json.dumps([shutil.which('lean'),os.environ['LEAN_PATH']]))"]
    result, lines = call(probe, args.cwd)
    if result:
        sys.exit("\n".join(lines))
    lean, old_path = json.loads(lines[-1])
    old_path = [str((args.cwd / name).resolve()) for name in old_path.split(os.pathsep) if name]
    mathlib_path = next((Path(p) for p in old_path if (Path(p) / "Mathlib").is_dir()), None)
    if mathlib_path is None:
        sys.exit("No compiled Mathlib in Lake's search path")
    checkout = next((d for d in mathlib_path.parents if (d / "Mathlib" / "Init.lean").is_file()), None)
    if checkout is None:
        sys.exit("Cannot locate the mathlib source checkout")
    code, actual = call(["git", "rev-parse", "HEAD"], checkout)
    if code or actual != [expected]:
        sys.exit(f"mathlib revision differs from the lock: {actual}, expected {expected}")
    sources = {f.stem: f for f in sorted(source_dir.glob("*.lean"))}
    graph = TopologicalSorter()
    for module, source in sources.items():
        imports = re.findall(r"^import\s+(\w+)\s*$", source.read_text(encoding="utf-8"), re.M)
        graph.add(module, *(name for name in imports if name in sources))
    graph.prepare()
    runs = []
    with tempfile.TemporaryDirectory(dir=source_dir) as tmp:
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join([tmp, *old_path])
        def compile_module(module):
            source = source_dir / (module + ".lean")
            command = [lean, "-o", str(Path(tmp) / (module + ".olean")), source.name]
            code, output = call(command, source_dir, env)
            return dict(source=source.name, sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                        command=["lean", "-o", "<clean-build>/" + module + ".olean", source.name],
                        exit_code=code, output=output, audit_errors=proof_errors(source, output))

        def failed(run):
            return run["exit_code"] or run["audit_errors"]

        with ThreadPoolExecutor(args.jobs) as executor:
            while graph.is_active():
                ready = sorted(graph.get_ready())
                batch = list(executor.map(compile_module, ready))
                runs.extend(batch)
                if any(failed(run) for run in batch):
                    break
                graph.done(*ready)
    report = dict(compiler=version, mathlib_commit=expected, runs=runs)
    data = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    if args.json:
        args.json.write_text(data, encoding="utf-8")
    else:
        print(data)
    if len(runs) != len(sources) or any(failed(run) for run in runs):
        sys.exit("\n".join(line for run in runs if failed(run) for line in run["output"] + run["audit_errors"]) or
                 "Incomplete Lean build")


if __name__ == "__main__":
    main()
