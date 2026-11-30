"""Replay the proof of the global minimum, including the isolating root and the full cover."""
import argparse
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    if not __debug__ or sys.flags.optimize or args.workers < 1:
        parser.error("enable assertions and specify at least one worker")
    for script, options in (("certify.py", []), ("planar.py", []),
                            ("global_check.py", ["--workers", str(args.workers)])):
        print(f"Running {script}", flush=True)
        subprocess.run([sys.executable, "-B", str(ROOT / script), *options],
                       cwd=ROOT, check=True)
    print("PASS: root isolation, core uniqueness, and exhaustive global exclusion.")


if __name__ == "__main__":
    main()
