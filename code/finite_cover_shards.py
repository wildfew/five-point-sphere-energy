"""Generate and optionally kernel-check the dyadic exterior subdivision using Lean's Std.

A successful final module needs neither Python arithmetic nor a trusted native evaluator.
The Python code chooses boxes and proof structure. Lean checks the intervals and splits.
Use a fresh --build-dir for an independent replay. Interrupted runs resume per module.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time
import zlib


PROJECT = Path(__file__).resolve().parents[1]
MODULES = ("FiniteCoverArithmetic", "FiniteCoverReplay", "FiniteCoverTree",
           "FiniteCoverCache", "FiniteCoverTrigData", "FiniteCoverVerified")
SCALE = 2**68
ROOT_BOX = ((0, 29*SCALE//128), (0, 13*SCALE//4),
            (-3*SCALE//16, 7*SCALE//8), (-3*SCALE//16, 7*SCALE//8))
HEADER = """
open FiniteCover
namespace FiniteCover.Data
set_option maxHeartbeats 0
set_option maxRecDepth 200000
"""
FOOTER = "\nend FiniteCover.Data\n"
Box = tuple[tuple[int, int], ...]


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


@dataclass
class Node:
    start: int
    stop: int
    box: Box
    axis: int | None = None
    left: Node | None = None
    right: Node | None = None


def parse(code: bytes, offset: int, box: Box) -> Node:
    if offset >= len(code):
        raise ValueError("Truncated tree")
    label = code[offset]
    if label in b"PL":
        return Node(offset, offset+1, box)
    if not ord("0") <= label <= ord("3"):
        raise ValueError(f"Invalid node at byte {offset}")
    axis = label - ord("0")
    lo, hi = box[axis]
    mid = (lo + hi)//2
    lhs = box[:axis] + ((lo, mid),) + box[axis+1:]
    rhs = box[:axis] + ((mid, hi),) + box[axis+1:]
    left = parse(code, offset+1, lhs)
    right = parse(code, left.stop, rhs)
    return Node(offset, right.stop, box, axis, left, right)


def box_literal(box: Box) -> str:
    return "#[" + ",".join(f"⟨({lo}),({hi})⟩" for lo, hi in box) + "]"


def frontier(node: Node, limit: int):
    if node.stop - node.start <= limit:
        yield node
        return
    yield from frontier(node.left, limit)
    yield from frontier(node.right, limit)


def declaration(node: Node, code: bytes, pack: int, lines: list[str],
                imports: dict[int, str] | None = None) -> str:
    if imports is not None and node.start in imports:
        return imports[node.start]
    name = f"node{node.start}"
    if node.stop - node.start <= pack:
        word = code[node.start:node.stop].decode("ascii")
        proof = f'.packed (s := "{word}") (by decide +kernel)'
    else:
        left = declaration(node.left, code, pack, lines, imports)
        right = declaration(node.right, code, pack, lines, imports)
        proof = f".fork {node.axis} (by decide) {left} {right}"
    lines.append(f"theorem {name} : Cover replayTest {box_literal(node.box)} :=\n  {proof}\n")
    return name


def write_text(path: Path, source: str) -> None:
    data = source.encode("utf-8")
    if not path.exists() or path.read_bytes() != data:
        path.write_bytes(data)


def generate(stage: Path, data: bytes, node: Node, pack: int, part: int) -> list[str]:
    pieces = list(frontier(node, part))
    modules = []
    names = {}
    for i, piece in enumerate(pieces):
        module = f"FiniteCoverPart{i:04d}"
        modules.append(module)
        lines = ["import FiniteCoverVerified\n", HEADER]
        names[piece.start] = declaration(piece, data, pack, lines)
        write_text(stage / (module + ".lean"), "\n".join(lines) + FOOTER)
    lines = [*(f"import {module}" for module in modules), HEADER]
    top = declaration(node, data, pack, lines, names)
    lines.append(f"theorem total : Cover replayTest rootBox := {top}")
    lines.append("""theorem exterior_total : Cover exterior rootBox := by
  rw [← show replayTest=exterior from funext replayTest_eq]
  exact total""")
    write_text(stage / "FiniteCoverTotal.lean", "\n".join(lines) + FOOTER +
               "\n#print axioms FiniteCover.Data.exterior_total\n")
    template = PROJECT / "code" / "FiniteGlobalVerified.lean.in"
    if template.exists():
        write_text(stage / "FiniteGlobalVerified.lean", template.read_text(encoding="utf-8"))
    return modules


def compile_module(lean: Path, stage: Path, name: str, memory: int) -> None:
    source = stage / f"{name}.lean"
    target = stage / f"{name}.olean"
    receipt = stage / f"{name}.checked.json"
    source_hash = digest(source.read_bytes())
    if receipt.is_file() and target.is_file():
        verified = json.loads(receipt.read_text(encoding="utf-8"))
        if verified == [source_hash, digest(target.read_bytes())]:
            return
    log = stage / f"{name}.log"
    temp = stage / f"{name}.partial.olean"
    env = dict(os.environ, LEAN_PATH=str(stage))
    command = [str(lean), "-j1", f"-M{memory}", "--root", str(stage),
               "-o", str(temp), str(source)]
    started = time.monotonic()
    with log.open("wb") as writer:
        result = subprocess.run(command, cwd=stage, env=env, stdout=writer,
                                stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"{name} failed ({result.returncode}):\n" +
                           log.read_text(encoding="utf-8", errors="replace")[-3500:])
    temp.replace(target)
    write_text(receipt, json.dumps([source_hash, digest(target.read_bytes())]))
    print(f"{name}: checked in {time.monotonic()-started:.1f} s", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-dir", required=True, type=Path)
    parser.add_argument("--lean", default="lean", help="Pinned Lean 4.24.0 executable")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--memory-mb", type=int, default=1100)
    parser.add_argument("--pack-nodes", type=int, default=64)
    parser.add_argument("--part-nodes", type=int, default=512)
    parser.add_argument("--tree", type=Path, default=PROJECT / "verification" / "finite-cover-tree.zlib")
    parser.add_argument("--run", action="store_true")
    parser.add_argument("--print-stage", action="store_true")
    args = parser.parse_args()
    if min(args.jobs, args.memory_mb, args.pack_nodes) < 1 or args.part_nodes < args.pack_nodes:
        parser.error("Use positive resource limits and part-nodes >= pack-nodes")
    executable = shutil.which(args.lean)
    if not executable:
        parser.error("Lean executable unavailable; use --lean")
    lean = Path(executable).resolve()
    lean_version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    if "version 4.24.0," not in lean_version:
        parser.error(f"Expected 4.24.0 but found {lean_version}")
    sources = {m: (PROJECT / "lean" / f"{m}.lean").read_bytes() for m in MODULES}
    compressed = args.tree.read_bytes()
    manifest = {"lean": lean_version, "generator": digest(Path(__file__).read_bytes()),
                "tree": digest(compressed), "pack_nodes": args.pack_nodes,
                "part_nodes": args.part_nodes,
                "inputs": {m: digest(data) for m, data in sources.items()}}
    json_manifest = json.dumps(manifest, sort_keys=True, indent=2)
    stage = args.build_dir.resolve() / digest(json_manifest.encode())[:16]
    if args.print_stage:
        print(stage)
        return
    stage.mkdir(parents=True, exist_ok=True)
    write_text(stage / "inputs.json", json_manifest)
    for module, contents in sources.items():
        path = stage / (module + ".lean")
        if not path.exists() or path.read_bytes() != contents:
            path.write_bytes(contents)
    code = zlib.decompress(compressed)
    tree = parse(code, 0, ROOT_BOX)
    if tree.stop != len(code):
        raise ValueError("Trailing nodes in the tree")
    modules = generate(stage, code, tree, args.pack_nodes, args.part_nodes)
    print(f"{len(code)} nodes, {len(modules)} modules\n{stage}", flush=True)
    if args.run:
        for name in MODULES:
            compile_module(lean, stage, name, args.memory_mb)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            work = [pool.submit(compile_module, lean, stage, name, args.memory_mb)
                    for name in modules]
            for future in as_completed(work):
                future.result()
        compile_module(lean, stage, "FiniteCoverTotal", args.memory_mb)


if __name__ == "__main__":
    main()

