"""Lend bounded spare CPU and RAM to an existing forward-running strict replay.

The main finite_cover_shards.py --run process works from the first module onward.
This optional standard-library helper starts at the opposite end and leaves a
buffer of unassigned modules for the main worker. Both write the same checked
source/module hash receipts. Keep a single helper per directory.
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import argparse
import ctypes
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

from finite_cover_shards import MODULES, digest, write_text


def available_mb() -> int:
    if sys.platform == "win32":
        class Memory(ctypes.Structure):
            _fields_ = [("length", ctypes.c_uint32), ("load", ctypes.c_uint32)] + [
                (name, ctypes.c_uint64) for name in
                ("physical", "available", "pagefile", "avail_pagefile",
                 "virtual", "avail_virtual", "avail_extended")]
        memory = Memory()
        memory.length = ctypes.sizeof(memory)
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(memory)):
            raise OSError("GlobalMemoryStatusEx failed")
        return memory.available//(1024**2)
    if sys.platform.startswith("linux"):
        for row in Path("/proc/meminfo").read_text().splitlines():
            if row.startswith("MemAvailable:"):
                return int(row.split()[1])//1024
    raise OSError("Available-memory measurement requires Windows or Linux")


def checked(stage, name):
    receipt = stage / (name + ".checked.json")
    artifact = stage / (name + ".olean")
    if not receipt.is_file() or not artifact.is_file():
        return False
    return json.loads(receipt.read_text()) == [
        digest((stage / (name + ".lean")).read_bytes()), digest(artifact.read_bytes())]


def compile_spare(stage, lean, module, memory):
    source = stage / (module + ".lean")
    out = stage / (module + ".spare.olean")
    log = stage / (module + ".log")
    args = [str(lean), "-j1", f"-M{memory}", "-DElab.async=false", "--root",
            str(stage), "-o", str(out), str(source)]
    started = time.monotonic()
    with log.open("wb") as f:
        result = subprocess.run(args, cwd=stage, stdout=f, stderr=subprocess.STDOUT,
                                env=dict(os.environ, LEAN_PATH=str(stage)))
    if result.returncode:
        raise RuntimeError(f"{module}: {result.returncode}; see {log}")
    target = stage / (module + ".olean")
    out.replace(target)
    write_text(stage / (module + ".checked.json"),
               json.dumps([digest(source.read_bytes()), digest(target.read_bytes())]))
    return f"{module} checked in {time.monotonic()-started:.1f} s"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("stage", type=Path)
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--jobs", type=int, default=3,
                    help="Maximum number of additional one-thread Lean processes")
    ap.add_argument("--reserve-mb", type=int, default=3000)
    ap.add_argument("--memory-mb", type=int, default=1100)
    ap.add_argument("--buffer", type=int, default=32)
    ap.add_argument("--first", type=int, help="First index of an optional spare-work range")
    ap.add_argument("--last", type=int, help="Last index of an optional spare-work range")
    args = ap.parse_args()
    if min(args.jobs, args.memory_mb, args.buffer) < 1 or args.reserve_mb < 0:
        ap.error("Invalid memory or job count")
    stage = args.stage.resolve()
    lean = shutil.which(args.lean)
    if not lean:
        ap.error("Cannot find Lean executable")
    lean = Path(lean).resolve()
    inputs = json.loads((stage / "inputs.json").read_text())
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    if version != inputs["lean"]:
        raise RuntimeError("Mismatched Lean version")
    for name in MODULES:
        if inputs["inputs"][name] != digest((stage / (name + ".lean")).read_bytes()):
            raise RuntimeError(f"Source digest mismatch for {name}")
        if not checked(stage, name):
            raise RuntimeError(f"An initialized stage with checked {name} is required")
    parts = sorted(p.stem for p in stage.glob("FiniteCoverPart*.lean"))
    if (args.first is None) != (args.last is None):
        ap.error("Specify --first and --last together")
    lock_name = "spare-workers.active"
    if args.first is not None:
        if not 0 <= args.first <= args.last < len(parts):
            ap.error("Invalid spare-work range")
        parts = parts[args.first:args.last+1]
        lock_name = f"spare-workers.{args.first:04d}-{args.last:04d}.active"
    unassigned = [p for p in parts if not checked(stage, p)]
    lock = stage / lock_name
    with lock.open("x") as f:
        f.write(str(os.getpid()))
    try:
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            active = {}
            last_submit = float("-inf")
            while True:
                while unassigned and (stage/(unassigned[0]+".checked.json")).exists():
                    unassigned.pop(0)
                while unassigned and (stage/(unassigned[-1]+".checked.json")).exists():
                    unassigned.pop()
                if len(unassigned) <= args.buffer and not active:
                    break
                now = time.monotonic()
                if (len(unassigned) > args.buffer and len(active) < args.jobs
                    and now-last_submit >= 3
                    and available_mb() >= args.reserve_mb+args.memory_mb):
                    module = unassigned.pop()
                    active[pool.submit(compile_spare, stage, lean, module, args.memory_mb)] = module
                    last_submit = now
                    print(f"Started {module}, {available_mb()} MiB available", flush=True)
                if active:
                    done, _ = wait(active, timeout=3, return_when=FIRST_COMPLETED)
                    for task in done:
                        active.pop(task)
                        print(task.result(), flush=True)
                else:
                    time.sleep(5)
    finally:
        lock.unlink(missing_ok=True)


if __name__ == "__main__":
    main()

