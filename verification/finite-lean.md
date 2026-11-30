# Verifying the finite five-point classification

The real-variable statement concerns all five distinct unit vectors. It gives the global energy bound for the fixed two-term potential and characterizes equality up to proper rotation and relabeling. Its static Lean proof accepts a subdivision certificate for the four-dimensional root box. The checked-in Python replay, the Lean compiled-evaluator replay, and the generated Lean kernel replay all use the same subdivision. [Static theorem](../lean/FiniteGlobal.lean) · [Physical hypothesis and energy](../lean/FiniteGlobalAssembly.lean)

## Default audit

Use Python 3.10 or newer, Git, and the Lean version in `lean/lean-toolchain`. In a fresh checkout, enter `lean` and run the following commands. The committed Lake manifest pins mathlib and its transitive dependencies.

```sh
lake exe cache get
lake build All
cd ..
python code/verify_lean.py --check-layout
python finite/verify.py
python finite/native/check.py --json finite-native.json
python code/verify_lean.py --jobs 2 --json static-kernel.json
```

`finite/verify.py` replays all 296,665 subdivision nodes and checks the local enclosures using integer interval arithmetic. The native Lean command proves the full physical theorem and reports the compiled decision procedure's two dependencies, `Lean.ofReduceBool` and `Lean.trustCompiler`, in `finite-native.json`. The separate static audit creates fresh compiled objects for every module in `lean/`, including the conditional theorem `FiveFiniteGlobal.classification_of_tree`. It checks printed axiom reports against `propext`, `Classical.choice`, and `Quot.sound`. Ordinary push and pull-request CI keeps the native and static transcripts in separate artifacts. [Native driver](../finite/native/check.py) · [Static audit](../code/verify_lean.py)

A targeted fresh check such as `python code/verify_lean.py --target FiniteCoverTree --json tree-definitions.json` compiles that module and its local dependencies. `--check-layout` checks the static module inventory and import graph without compiling proofs. After adding a top-level Lean module, `--sync-layout` updates both `lean/All.lean` and `lean/lakefile.toml`.

## Full kernel replay

The full kernel-only check of `FiveFiniteGlobal.classification` remains to be done. The [kernel-only replay guide](finite-kernel.md) gives the commands and the success criteria. The [compiled-evaluator transcript](finite-native.json) records the end-to-end check that uses `native_decide`.
