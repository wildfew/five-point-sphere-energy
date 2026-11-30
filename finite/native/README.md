# The complete finite theorem using compiled evaluation

The endpoint `FiveFiniteNative.classification` quantifies over the five distinct unit vectors of the original problem. It states that the energy of the isolated representative is a lower bound for every configuration. Equality holds exactly for a rotation of determinant one and a permutation of the five labels. The definitions of the representative and its rational energy enclosure are in [FiniteLocalRoot.lean](../../lean/FiniteLocalRoot.lean).

From the repository root, using the pinned Lean project, run

```sh
cd lean
lake exe cache get
lake build
cd ..
python finite/native/check.py --json native-run.json
```

The driver decompresses [the stored subdivision](../subdivision.zlib) to its 296,665-character prefix encoding. The Lean program recomputes the relevant inequalities for every terminal box and verifies that the children cover their parent. In [FiniteTreeNative.lean](FiniteTreeNative.lean), `native_decide` evaluates that single closed Boolean proposition. This adds the compiler to the trusted components for that calculation. The driver prints the axiom dependencies of both the tree and the [physical theorem](FiniteGlobalNative.lean). The real-variable implication from any accepted box to the original energy is proved independently in [FiniteCoverPhysical.lean](../../lean/FiniteCoverPhysical.lean). [Lean's explanation of compiled evaluation](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)

The [verification guide](../../verification/README.md) identifies the strictly kernel-checked declarations and explains the generated tree proof for readers who wish to replay the same finite arithmetic in the kernel.
