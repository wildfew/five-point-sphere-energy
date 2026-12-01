# arXiv Endorsement
If you are willing to endorse my arXiv submission, please visit the following link:
https://arxiv.org/auth/endorse?x=VG7MO9
Alternatively, you may use the endorsement code: VG7MO9
Your support is greatly appreciated — thank you!

# Energy minimization for five points on the sphere

- **Unique finite ground state.** At mixing weight $w=1/3$, the inverse-power mixture with squared-distance exponents $10$ and $64$ has a unique five-point ground state up to proper rotation and relabeling. Its minimum energy is approximately $8.037909620208753$. [Theorem 1a](PAPER.md#the-unique-ground-state-at-finite-exponents) · [Interval proof](finite/README.md)
- **Counterexample.** We refute Conjecture 3.1 in Henry Cohn's ICM 2010 survey. The conjecture, originally proposed by Ballinger et al., predicts that for every completely monotonic potential of squared chord distance, either the triangular bipyramid or a square pyramid minimizes the energy of five points on the unit sphere. For $s=2(1-\langle x,y\rangle)$, the squared chord distance, the mixture $V_w(s)=(2/s)^{10}+w(2/s)^{64}$ admits one explicit configuration that beats both families by more than $3/1000$ for every $w\in[3/10,2/5]$. [ICM survey, p. 2429 (PDF p. 14)](https://arxiv.org/pdf/1003.3053#page=14) · [Original conjecture](https://arxiv.org/abs/math/0611451v1) · [Lean certificate](lean/WeightInterval.lean)
- **Two-scale limit.** For two independently chosen normalized Gaussian or Riesz kernels of steepness $p$ and $K$, we determine the limiting global minimum in all three regimes of $K/p^2$. At equal weights the limiting energy has a first-order transition at $c_*\approx 0.1277363$, where $c=\lim K/p^2$ parametrizes the critical limit. [Proof](TWO-SCALE.md) · [Transition](EQUAL-WEIGHTS.md)

[V2 PDF](en/paper.pdf) · [Read online](PAPER.md) · [LaTeX source](en/paper.tex) · [Verification guide](verification/README.md) · [V1 archive](v1/README.md)

## New in V2

- **Finite classification.** V1 gave an explicit configuration that beat both conjectured families. V2 identifies the global minimizer at $w=1/3$ and isolates its two depths near $0.01773636$ and $0.20153981$. [Interval proof](finite/README.md)
- **Replayable verification.** V2 adds a complete integer-interval subdivision certificate and records a Lean 4.24.0 check of `FiveFiniteNative.classification` using `native_decide`, which relies on Lean's compiler. The full kernel-only replay remains pending. [Verification record](verification/finite-native.json) · [Kernel-only replay guide](verification/finite-kernel.md)

Unrefereed preprint. Corrections are welcome through Issues. OpenAI Codex assisted with research, proof construction, drafting and verification.

<details>
<summary>Reproduction</summary>

Run the exact-arithmetic checker from the repository root.

```sh
python code/certificate.py
python finite/verify.py
```

Regenerate the [figure](figures/five_point_crossover.png) with Python 3.10.

```sh
python -m pip install -r figures/requirements.txt
python figures/plot_crossover.py
```

Check the formal proofs with Lean 4.24.0 and Lake.

```sh
cd lean
lake exe cache get
lake build
cd ..
python finite/native/check.py --json native-run.json
python code/verify_lean.py --json static-run.json
```

`finite/native/check.py` replays the compiled-evaluation check for Theorem 1a. `code/verify_lean.py` audits the checked-in library with the standard kernel axioms. [Commands and recorded scope](verification/finite-lean.md)

Run `python code/build_paper.py` with Pandoc and Tectonic to regenerate the manuscript. [Build instructions](code/build_paper.py) · [License status](LICENSE.md)

</details>
