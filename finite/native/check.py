"""Replay the full tree using Lean's compiled evaluator and check the physical theorem."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zlib

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
LEAN = PROJECT / "lean"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(command, cwd, env=None):
    return subprocess.run(command, cwd=cwd, env=env, text=True, encoding="utf8",
                          errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--lean", help="use a prepared Lean executable and its LEAN_PATH")
    parser.add_argument("--tree-only", action="store_true")
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    if args.lean:
        lean, search = str(Path(args.lean).resolve()), os.environ["LEAN_PATH"]
    else:
        probe = run([args.lake, "env", sys.executable, "-c",
                     "import json, os, shutil; print(json.dumps([shutil.which('lean'),os.environ['LEAN_PATH']]))"], LEAN)
        if probe.returncode:
            sys.exit(probe.stdout)
        lean, search = json.loads(probe.stdout.splitlines()[-1])
    search = os.pathsep.join(str((LEAN / p).resolve()) for p in search.split(os.pathsep) if p)
    version = run([lean, "--version"], LEAN)
    if version.returncode or "version 4.24.0," not in version.stdout:
        sys.exit("Lean 4.24.0 required. " + version.stdout)
    packed = (HERE.parent / "subdivision.zlib").read_bytes()
    raw = zlib.decompress(packed)
    if set(raw) - set(b"0123PL") or len(raw) != 296665:
        sys.exit("Unexpected subdivision encoding")
    modules = ["FiniteTreeNative"] if args.tree_only else ["FiniteTreeNative", "FiniteGlobalNative"]
    report = dict(compiler=version.stdout.strip(), certificate_sha256=digest(packed),
                  prefix_encoding_sha256=digest(raw), nodes=len(raw), runs=[])
    with tempfile.TemporaryDirectory(dir=LEAN) as scratch:
        temp = Path(scratch)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([scratch, search]))
        (temp / "subdivision.txt").write_bytes(raw)
        for mod in modules:
            filename = mod + ".lean"
            source = (HERE / filename).read_bytes()
            (temp / filename).write_bytes(source)
            cmd = [lean, "-j1", "-s", "65536", "--root", str(temp), "-o", str(temp / (mod + ".olean")), str(temp / filename)]
            checked = run(cmd, temp, env)
            print(checked.stdout, end="", flush=True)
            out = checked.stdout.splitlines()
            groups = re.findall(r"depends on axioms:\s*\[([^\]]+)\]", checked.stdout)
            if checked.returncode or len(groups) != 1:
                sys.exit(checked.returncode or "Missing axiom report")
            axioms = sorted(x.strip() for x in groups[0].split(","))
            extra = set(axioms) - {"propext", "Quot.sound", "Classical.choice"}
            if extra != {"Lean.trustCompiler", "Lean.ofReduceBool"}:
                sys.exit("Unexpected compiled-decision dependency: " + repr(axioms))
            report["runs"].append(dict(source=filename, sha256=digest(source),
                                       command=["lean", "-j1", "-s", "65536", "--root", "<stage>", "-o", "<stage>/" + mod + ".olean", "<stage>/" + filename], exit_code=0, output=out, axioms=axioms))
    if args.json:
        args.json.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf8")


if __name__ == "__main__":
    main()
