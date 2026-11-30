# Five-point energy minimization on the sphere

- **Counterexample.** We refute Conjecture 3.1 in Henry Cohn's ICM 2010 survey. The conjecture, originally proposed by Ballinger et al., predicts that for every completely monotonic potential of squared chord distance, either a triangular bipyramid or a square pyramid minimizes the energy of five points on the unit sphere. For the Riesz mixture $V_w(s)=(2/s)^{10}+w(2/s)^{64}$, one explicit configuration beats both families by more than $3/1000$ for every $w\in[3/10,2/5]$. [ICM survey, p. 2429](https://arxiv.org/pdf/1003.3053#page=14) · [Original conjecture](https://arxiv.org/abs/math/0611451v1) · [Lean certificate](lean/WeightInterval.lean)
- **Two-scale limit.** For two independently chosen normalized Gaussian or Riesz kernels of steepness $p$ and $K$, we determine the limiting global minimum in all three regimes of $K/p^2$. The equal-weight critical limit has a first-order phase transition. [Proof](TWO-SCALE.md) · [Transition](EQUAL-WEIGHTS.md)

[English PDF](en/paper.pdf) · [Read online](PAPER.md) · [LaTeX source](en/paper.tex) · [中文简稿](zh/paper.pdf) · [Verification guide](verification/README.md)

Unrefereed preprint. Corrections are welcome through Issues. OpenAI Codex assisted with research, proof construction, drafting and verification.

<details>
<summary>Reproduction</summary>

Run the exact-arithmetic checker from the repository root.

```sh
python code/certificate.py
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
python code/verify_lean.py
```

Run `python code/build_paper.py` with Pandoc and Tectonic to regenerate the manuscripts. [Build instructions](code/build_paper.py) · [Publication notes](PUBLICATION.zh-CN.md) · [License status](LICENSE.md)

</details>
