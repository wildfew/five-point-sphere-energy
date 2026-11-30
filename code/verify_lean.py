"""Compile the checked-in Lean library, optionally including the generated exterior proof."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import json
import os
import re
import shutil
from pathlib import Path
import subprocess
import sys
import tempfile


STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ROOT = Path(__file__).resolve().parents[1]
SOURCE_DIR = ROOT / "lean"
ENDPOINT = "FiniteGlobalVerified"


def discover(directory):
    return {p.stem: p for p in sorted(directory.glob("*.lean")) if p.name != "lakefile.lean"}


def imports(source):
    return re.findall(r"^import\s+([\w.]+)[ \t]*$", source.read_text(encoding="utf-8"), re.M)


def check_layout(sources, sync=False):
    lakefile = SOURCE_DIR / "lakefile.toml"
    text = lakefile.read_text(encoding="utf-8")
    header, separator, _ = text.partition("[[lean_lib]]")
    if not separator:
        raise SystemExit("Missing Lean library declarations in lakefile.toml")
    modules = sorted(sources.keys() - {"All"})
    all_text = "".join(f"import {m}\n" for m in modules)
    lake_text = header + "".join(f'[[lean_lib]]\nname = "{m}"\n' for m in [*modules, "All"])
    for file, expected in [(SOURCE_DIR / "All.lean", all_text), (lakefile, lake_text)]:
        if file.read_text(encoding="utf-8") != expected:
            if not sync:
                raise SystemExit(f"{file.name} differs from the flat source inventory. "
                                 "Run python code/verify_lean.py --sync-layout")
            file.write_text(expected, encoding="utf-8")


def add_generated(sources, directory):
    if not directory.is_dir():
        raise SystemExit(f"Generated directory does not exist: {directory}")
    generated = discover(directory)
    for name in ["FiniteCoverTotal", ENDPOINT]:
        if name not in generated:
            raise SystemExit(f"Generated source {name}.lean is missing from {directory}")
    # Some replay generators also stage copies of the standalone arithmetic library.
    for name in sorted(sources.keys() & generated.keys()):
        if sources[name].read_text(encoding="utf-8") != generated[name].read_text(encoding="utf-8"):
            raise SystemExit(f"Generated directory shadows the checked-in module {name}")
        del generated[name]
    template = ROOT / "code" / (ENDPOINT + ".lean.in")
    if generated[ENDPOINT].read_text(encoding="utf-8") != template.read_text(encoding="utf-8"):
        raise SystemExit("Generated global theorem differs from the checked-in template")
    sources.update(generated)
    return generated


def generated_lake(directory, modules):
    # The generated package registers each top-level shard, independent of the shard count.
    try:
        local_path = Path(os.path.relpath(SOURCE_DIR, directory)).as_posix()
    except ValueError:  # Windows paths on different drives.
        local_path = SOURCE_DIR.as_posix()
    text = (f'name = "fivepointreplay"\nversion = "0.1.0"\n'
            f'defaultTargets = ["{ENDPOINT}"]\n\n'
            f'packagesDir = {json.dumps(local_path + "/.lake/packages")}\n\n'
            f'[[require]]\nname = "fivepoint"\npath = {json.dumps(local_path)}\n\n'
            f'[[lean_lib]]\nname = "{ENDPOINT}"\nroots = [\n')
    text += "".join(f'  "{name}",\n' for name in sorted(modules)) + "]\n"
    (directory / "lakefile.toml").write_text(text, encoding="utf-8")
    shutil.copyfile(SOURCE_DIR / "lean-toolchain", directory / "lean-toolchain")
    manifest = json.loads((SOURCE_DIR / "lake-manifest.json").read_text(encoding="utf-8"))
    for dependency in manifest["packages"]:
        dependency["inherited"] = True
    manifest["name"] = "fivepointreplay"
    manifest["packagesDir"] = local_path + "/.lake/packages"
    manifest["packages"].insert(0, dict(type="path", name="fivepoint", scope="", dir=local_path,
                                        inherited=False, configFile="lakefile.toml", manifestFile="lake-manifest.json"))
    (directory / "lake-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")


def dependency_graph(sources, targets):
    deps = {}
    visit = list(targets)
    while visit:
        name = visit.pop()
        if name in deps:
            continue
        if name not in sources:
            raise SystemExit(f"Lean module {name} was requested or imported but has no source")
        local = []
        for dep in imports(sources[name]):
            if dep.split(".")[0] in {"Mathlib", "Lean", "Std", "Init", "Batteries"}:
                continue
            local.append(dep)
        deps[name] = local
        visit.extend(local)
    return deps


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
    source_dir = SOURCE_DIR
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cwd", type=Path, default=source_dir,
                        help="directory with the project's pinned Lake/mathlib environment")
    parser.add_argument("--json", type=Path)
    parser.add_argument("--jobs", type=int, default=2, help="parallel independent Lean processes")
    parser.add_argument("--target", action="append", metavar="MODULE",
                        help="check this module and all its local imports (repeatable)")
    parser.add_argument("--generated-dir", type=Path, metavar="DIR",
                        help="include generated replay modules and the unconditional classification")
    actions = parser.add_mutually_exclusive_group()
    actions.add_argument("--check-layout", action="store_true", help="check module inventory and imports only")
    actions.add_argument("--sync-layout", action="store_true", help="update the checked-in module inventory")
    actions.add_argument("--write-generated-lake", action="store_true",
                         help="write a standalone Lake package into --generated-dir")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.write_generated_lake and not args.generated_dir:
        parser.error("--write-generated-lake requires --generated-dir")
    if args.generated_dir and args.target:
        parser.error("--generated-dir audits the complete package and cannot be restricted with --target")
    sources = discover(source_dir)
    check_layout(sources, sync=args.sync_layout)
    if args.generated_dir:
        args.generated_dir = args.generated_dir.resolve()
        generated = add_generated(sources, args.generated_dir)
    deps = dependency_graph(sources, args.target or list(sources))
    graph = TopologicalSorter(deps)
    graph.prepare()
    if args.write_generated_lake:
        generated_lake(args.generated_dir, generated)
    if args.check_layout or args.sync_layout or args.write_generated_lake:
        print(f"Registered {len(deps)} modules; local import closure complete. No proofs compiled.")
        return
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
    runs = []
    with tempfile.TemporaryDirectory(dir=source_dir) as tmp:
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join([tmp, *old_path])
        def compile_module(module):
            source = sources[module]
            command = [lean, "-j", "1", "-o", str(Path(tmp) / (module + ".olean")), source.name]
            code, output = call(command, source.parent, env)
            return dict(source=source.name, sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                        command=["lean", "-j", "1", "-o", "<clean-build>/" + module + ".olean", source.name],
                        exit_code=code, output=output, audit_errors=proof_errors(source, output))

        def failed(run):
            return run["exit_code"] or run["audit_errors"]

        with ThreadPoolExecutor(args.jobs) as executor:
            active = {}
            while graph.is_active():
                for module in graph.get_ready():
                    active[executor.submit(compile_module, module)] = module
                done, _ = wait(active, return_when=FIRST_COMPLETED)
                errors = False
                for future in done:
                    module = active.pop(future)
                    run = future.result()
                    runs.append(run)
                    if failed(run):
                        errors = True
                    else:
                        graph.done(module)
                if errors:
                    for future in active:
                        future.cancel()
                    break
    runs.sort(key=lambda run: run["source"])
    if args.generated_dir:
        endpoint = next((r for r in runs if r["source"] == ENDPOINT + ".lean"), None)
        if endpoint and not any("'FiveFiniteGlobal.classification' depends on axioms:" in line
                                or "'FiveFiniteGlobal.classification' does not depend on any axioms" in line
                                for line in endpoint["output"]):
            endpoint["audit_errors"].append("Missing printed axiom audit of the final classification")
    report = dict(compiler=version, mathlib_commit=expected,
                  scope="generated and static" if args.generated_dir else "static",
                  targets=args.target or ["All", *([ENDPOINT] if args.generated_dir else [])], runs=runs)
    data = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    if args.json:
        args.json.write_text(data, encoding="utf-8")
    else:
        print(data)
    if len(runs) != len(deps) or any(failed(run) for run in runs):
        sys.exit("\n".join(line for run in runs if failed(run) for line in run["output"] + run["audit_errors"]) or
                 "Incomplete Lean build")


if __name__ == "__main__":
    main()
