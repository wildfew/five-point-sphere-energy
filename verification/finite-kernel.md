# Kernel-only replay of Theorem 1a

The full kernel-only check of `FiveFiniteGlobal.classification` remains to be done. This guide describes how to check the complete subdivision in the Lean kernel and use it to prove global optimality and the equality characterization for the fixed-weight problem. The existing check of `FiveFiniteNative.classification` uses `native_decide` and relies on Lean's compiler. [Compiled-evaluation record](finite-native.json)

## Fresh audit

Use Python 3.10 or newer, Git, and the Lean 4.24.0 toolchain specified in `lean/lean-toolchain`. From the repository root, enter `lean/` and fetch the mathlib cache using the pinned Lake manifest.

```sh
cd lean
lake exe cache get
```

Stay in `lean/`. In Bash, generate the replay sources and run the audit as follows.

```sh
python ../code/finite_cover_shards.py --build-dir .lake/finite-replay
stage=$(python ../code/finite_cover_shards.py --build-dir .lake/finite-replay --print-stage)
python ../code/verify_lean.py --generated-dir "$stage" --jobs 2 --json full-kernel.json
```

In PowerShell, use this equivalent sequence from `lean/`.

```powershell
python ../code/finite_cover_shards.py --build-dir .lake/finite-replay
$stage = python ../code/finite_cover_shards.py --build-dir .lake/finite-replay --print-stage
python ../code/verify_lean.py --generated-dir "$stage" --jobs 2 --json full-kernel.json
```

The generator uses the published subdivision and creates 1,198 proof modules with its default settings. `FiniteCoverTotal.lean` joins their results into `FiniteCover.Data.exterior_total`. `FiniteGlobalVerified.lean` uses that certificate to prove `FiveFiniteGlobal.classification` for every admissible configuration. [Source generator](../code/finite_cover_shards.py) · [Final theorem template](../code/FiniteGlobalVerified.lean.in)

A successful fresh audit exits with code 0. In `lean/full-kernel.json`, look for the `FiniteGlobalVerified.lean` entry with `exit_code` equal to 0, an empty `audit_errors` list, and the printed axiom report for `FiveFiniteGlobal.classification`. That report may list only `propext`, `Classical.choice`, and `Quot.sound`. Keep the JSON alongside the commit identifier for the checkout you verified. The repository also provides a manual `full_kernel` workflow for a self-hosted Linux runner. [Audit script](../code/verify_lean.py) · [Workflow](../.github/workflows/verify.yml)

## Incremental Lake build

To reuse compiled fragments across sessions, run the following from `lean/` after generating the sources and setting the stage variable for your shell. Rerun the same Lake build to resume after interruption.

```sh
python ../code/verify_lean.py --generated-dir "$stage" --write-generated-lake
lake -d "$stage" build FiniteGlobalVerified
```

Then enter the generated directory and print the final theorem's axiom report.

```sh
cd "$stage"
lake env lean FiniteGlobalVerified.lean
```

Look for the same restriction to standard axioms in the printed report for `FiveFiniteGlobal.classification`. The fresh audit above produces the complete machine-readable report.
