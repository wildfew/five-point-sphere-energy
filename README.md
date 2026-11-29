# Five repelling particles on a sphere

Unrefereed research preprint. Corrections and pointers to earlier work are welcome through the repository's Issues tab.

| Manuscript | PDF | LaTeX source | Markdown |
|---|---|---|---|
| English, including both proof appendices | [Full paper](en/paper.pdf) | [Source](en/paper.tex) | [Read online](PAPER.md) |
| 中文简稿 | [中文 PDF](zh/paper.pdf) | [中文源稿](zh/paper.tex) | [在线阅读](PAPER.zh-CN.md) |

[Theorem-by-theorem verification](verification/README.md) · [Two-scale proof](TWO-SCALE.md) · [Equal-weight transition](EQUAL-WEIGHTS.md) · [发布说明](PUBLICATION.zh-CN.md)

An explicit configuration refutes the five-point conjecture of Ballinger, Blekherman, Cohn, Giansiracusa, Kelly and Schürmann (2006), restated as Conjecture 3.1 in Cohn's 2010 ICM lecture. It excludes the triangular bipyramid and **every height** of the square pyramid for a positive sum of two Riesz potentials. [Original conjecture](https://arxiv.org/html/1003.3053) · [Literature and benchmark comparison](RESEARCH_LOG.md)

With $s$ denoting squared chord distance use $V(s)=(2/s)^{10}+(2/s)^{64}/3$. Place a point at the north pole and place the other four at azimuths $0,\pi,\pi/2,3\pi/2$. The first opposite pair is at vertical coordinate $-1/50$, the other at $-1/5$. The witness energy is below $8.041$. The bipyramid exceeds $8.053$ and every square pyramid exceeds $8.076$. Lean proves a strict energy gap greater than $3/1000$ against both proposed families for every weight in $[3/10,2/5]$. [Closed-interval theorem](lean/WeightInterval.lean)

![Finite witness and two-scale minimum](figures/five_point_crossover.png)

For normalized repulsions of steepness $p$ and $K$, the manuscript computes the limiting ground-state energy across the scale ratio $K/p^2$. At equal weight the limiting energy has a first-order transition at approximately $0.1277363$. The global infimum over sphere configurations, including its lower bound, is formalized in all three regimes. The equal-weight limiting curve has a strictly positive left derivative at its unique crossing and a zero right derivative. [Global limits](lean/GlobalFive.lean) · [Equal-weight phase theorem](lean/PhasePhysical.lean). The right panel illustrates this limiting problem. The coordinates in the left panel give the separate exact finite counterexample.

## Reproduction

From the repository root use Python 3 to run the standard-library rational checker.

~~~sh
python code/certificate.py
~~~

The checker reads the [exact rational Gram matrix](verification/witness.json) and verifies the ten unordered interactions. Its expected output is [certificate.json](verification/certificate.json). To regenerate the figure, use Python 3.10 and the versions recorded alongside the plot.

~~~sh
python -m pip install -r figures/requirements.txt
python figures/plot_crossover.py
~~~

For the formal verification use Lean 4.24.0 and Lake. The Lean directory pins mathlib at the commit listed in the verification report. From the repository root:

~~~sh
cd lean
lake exe cache get
lake build
cd ..
python code/verify_lean.py
~~~

The [compiler transcript](verification/lean.json) records the Lean version, mathlib revision, hashes and axiom reports. The GitHub Actions workflow repeats the checks on pushes and pull requests. To regenerate the two PDFs and TeX sources from Markdown, put Pandoc and Tectonic on your PATH and run `python code/build_paper.py`. [Build script and font requirements](code/build_paper.py)

OpenAI Codex assisted with research, proof construction, drafting and verification. The English preprint describes the scope. [Verification map](verification/README.md) · [Research log](RESEARCH_LOG.md) · [License status](LICENSE.md)
