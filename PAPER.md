# Five repelling particles on a sphere can break both conjectured ground-state symmetries

**Qiwei Zhang**

Research manuscript · 29 November 2026 · Preprint for independent review

## Abstract

Ballinger, Blekherman, Cohn, Giansiracusa, Kelly and Schürmann conjectured in 2006 that for every completely monotonic potential of squared distance, five points on the unit sphere have a ground state that is either the triangular bipyramid or a square pyramid. We refute the conjecture with two positive inverse powers and five explicit points. The same points beat both proposed families for every mixing coefficient in $[3/10,2/5]$. Every minimizer in that interval lacks an antipodal pair and lacks four vertices forming a square. We also determine the sharp limiting ground-state energy for mixtures of two short-range Gaussian or Riesz interactions as their strengths increase. The ratio of the larger steepness to the square of the smaller one controls the transition. At its critical scale we reduce optimization over all five-particle configurations to an explicit scalar variational problem.

## The conjecture and the counterexample

Write $S^2=\{v\in\mathbb R^3:\|v\|=1\}$, $g_{ij}=v_i\cdot v_j$, and let $s_{ij}=2(1-g_{ij})$ be squared chord distance. The energy counts each pair once. The conjecture states that for each completely monotonic potential $V(s)$, a regular triangular bipyramid or a square pyramid of some height minimizes $\sum_{i<j}V(s_{ij})$. Complete monotonicity means $(-1)^j V^{(j)}(s)\ge0$ for all integers $j\ge0$. The authors proposed this after experiments on point configurations. Cohn stated it as Conjecture 3.1 at the 2010 International Congress of Mathematicians. [Original 2006 statement, p. 12](https://arxiv.org/pdf/math/0611451v1) · [2009 journal article](https://doi.org/10.1080/10586458.2009.10129052) · [Cohn, ICM, p. 2429](https://arxiv.org/pdf/1003.3053)

**Theorem 1.** For every $w\in[3/10,2/5]$ the conjecture fails for the interaction
$$
V_w(s)=(2/s)^{10}+w(2/s)^{64}.
$$
Use the north pole together with
$$
(\pm\sqrt{1-x^2},0,-x),\qquad(0,\pm\sqrt{1-y^2},-y),\qquad
x=1/50,\quad y=1/5 .
$$
For this configuration the energy is strictly below that of every configuration containing an antipodal pair, and below that of every configuration containing the four vertices of an inscribed square. The gap to either class is greater than $3/1000$, uniformly over the stated weight interval.

Deepening either pair lowers its two inner products with the north pole. The four inner products between the pairs all equal $xy$, so keeping one pair shallow limits the increase in those four energy terms as the other moves deeper.

For $w=1/3$ the following numbers use the same normalization.

| Five-particle configuration | Energy or uniform lower bound |
|---|---:|
| Explicit two-latitude configuration | $8.040675755040\ldots$ |
| Regular triangular bipyramid | $8.053001152253\ldots$ |
| Any square pyramid, any height | $\ge 8.076638281409\ldots$ |

The table gives rounded values. The proof below uses exact rational bounds. A minimizer exists because the sphere is compact and the potential tends to infinity at a collision.

## Exact finite certificate

Put $f(t)=V_w(2(1-t))$ and denote the energy of the displayed configuration with variable depths by $P(x,y)$. Direct dot products give
$$
P(x,y)=2f(-x)+2f(-y)+4f(xy)+f(2x^2-1)+f(2y^2-1).
$$
The identity $(-1)^j(d/ds)^js^{-n}=(n)_j s^{-n-j}$, where $(n)_j$ is the rising factorial, shows that $V_w$ is completely monotonic on $s>0$.

The triangular bipyramid is $P(0,1/2)$ up to rotation. Its six pole-to-equator products are zero. Its other four products are $-1,-1/2,-1/2,-1/2$. In fact, if two of the five points are $\pm u$, convexity gives $f(u\cdot v)+f(-u\cdot v)\ge2f(0)$ for each remaining $v$. Those three unit vectors have sum of mutual products at least $-3/2$, by expanding the squared norm of their sum. Jensen's inequality and monotonicity give total energy at least $f(-1)+6f(0)+3f(-1/2)$, attained by the bipyramid.

The energy of a right square pyramid is $S(r)=P(r,r)$ for $-1<r<1$. This includes both choices of pole. For an oblique apex $a$ above a square whose center is $z n$, the average of the four apex products is $z(a\cdot n)\ge-|z|$. Convexity and monotonicity put the apex interaction above $4f(-|z|)$, attained at the farther pole. Thus a lower bound for $S$ holds for every five-point set containing an inscribed square.

Set $w_{10}=1$, $w_{64}=w$, and $d_n=4+2^{1-n}$. The opposite-base products give
$$
S(r)=\sum_{n=10,64}w_n\big[4(1+r)^{-n}+d_n(1-r^2)^{-n}\big].
$$
Here and below a sum marked $n=10,64$ runs over those two indices. Take $h=1/15$, and put
$$
A=\sum_{n=10,64}4w_n n(1+h)^{-n-1},\quad
B=\sum_{n=10,64}w_n d_n n(1-h^2)^{-n-1}.
$$
Apply the supporting line of $v^{-n}$ separately to $1+r$ and $1-r^2$, at $1+h$ and $1-h^2$. Completing the square proves the following bound over the whole height interval:
$$
S(r)\ \ge\ S(h)-A(r-h)+B(r^2-h^2)
\ \ge\ L(w):=S(h)-\frac{(A-2Bh)^2}{4B}.
$$
All entries used in $L$, $P(1/50,1/5)$ and $P(0,1/2)$ are rational. The following strict *lower* bounds on the two differences follow by substituting the displayed fractions and cross-multiplying positive denominators.

| $w$ | Bipyramid minus witness | $L(w)$ minus witness |
|---:|---:|---:|
| $3/10$ | $>3/1000$ | $>43/1000$ |
| $1/3$ | $>12/1000$ | $>35/1000$ |
| $2/5$ | $>30/1000$ | $>3/1000$ |

For each fixed comparison configuration its energy difference from the witness is affine in $w$. The two endpoint rows imply the uniform gap for every intermediate $w$, even as the optimal pyramid height changes. This proves Theorem 1. The Python certificate evaluates the bounds with integer arithmetic. [Rational certificate](code/certificate.py) · [Lean verification](verification/README.md)

**Rotational symmetry.** Every ground state in Theorem 1 has at most one nonidentity proper rotation. A rotation of order three on five distinct points requires the two axial poles and one orbit of length three. A rotation of order four requires an inscribed square. A rotation of order five requires a regular pentagon on a latitude. Its five adjacent products are at least $\cos(2\pi/5)>1/4$, giving energy greater than $5(4/3)^{10}$, already greater than every witness energy in the interval by the endpoint values and affinity. Orders exceeding five are impossible. A finite rotation group of exponent two is abelian, as $(ab)^2=1$ implies $ab=ba$. Two distinct commuting half-turns in three dimensions have perpendicular axes and generate a group of order four with no common fixed point on the sphere. All its orbits have even size, which cannot cover five points. The action is finite and faithful because a rotation fixing two nonparallel vectors is the identity.

## Ground-state energies at two repulsive scales

![Two different latitudes of the finite witness and limiting ground-state energies](figures/five_point_crossover.png)

**Figure 1.** The left panel shows the coordinates from Theorem 1. The right panel plots the scalar variational formula below at $w=1$ against the optimum restricted to square pyramids and the bipyramid value. The plotted curves are numerical evaluations of the analytic formula. [Plot and numerical checks](figures/plot_crossover.py)

Let each interaction $H_t$ independently be either $H_t(g)=\exp(tg)$ or $H_t(g)=(1-g)^{-t}$. The first is a positive constant times a Gaussian of squared chord distance, the second a normalized Riesz potential. Normalization makes both equal to one on orthogonal pairs, so the relative weight $w>0$ has a fixed meaning. Write the global minimum as
$$
M(p,K;w)=\min_{X\subset S^2,\ |X|=5}\sum_{i<j}\big[H_p(g_{ij})+wH_K(g_{ij})\big].
$$
Assume $p\to\infty$, $K\ge p$ and fixed $w>0$. The infimum over distinct configurations is attained for all sufficiently large $K$. Indeed, the north pole and an equatorial square have only nonpositive correlations, so their energy is at most $B=10(1+w)$. Both hard kernels satisfy $H_K(g)\ge e^{Kg}$ for $g<1$. All configurations in the energy sublevel $E\le B$ therefore satisfy $g_{ij}\le\log(B/w)/K<1$ for sufficiently large $K$. The closed set of sphere configurations obeying this uniform separation is compact, both kernels are continuous there, and it contains the trial configuration.

**Theorem 2.** The following limits hold for all four choices of the two kernels.
$$
\lim M(p,K;w)=
\begin{cases}
4+4w,&K/p^2\to0,\\[2pt]
4+\displaystyle\inf_{a,b\ge0}\big[2e^{-a}+2e^{-b}+4w e^{c ab}\big],&K/p^2\to c\in(0,\infty),\\[2pt]
6+4w,&K/p^2\to\infty.
\end{cases}
$$
For $K/p^2\to\infty$ the optimum over the two originally proposed families tends to $\min(6+6w,8+4w)$. At $w=1$ the global minimum tends to 10, and the minimum over those families tends to 12. All asymptotically minimizing configurations in this regime converge up to congruence to an equatorial square and one pole. At the slow scale, one base pair retreats from the pole and one remains in contact at leading order. The finite-scale asymmetry survives in the energy even though the limiting shape has fourfold symmetry.

At the critical scale, setting $u=ab$ reduces the infimum to a one-variable problem. The limiting energy is $6+4w$ whenever $2wc\ge1$. The proof gives the exact threshold and an example with two finite, unequal optimal depths. [Proof of Theorem 2](TWO-SCALE.md)

**Mixtures of soft interactions.** In the last regime one may replace the slow term by an arbitrary positive mixture of the two kernel types with steepness supported on $[a_K,b_K]$, where $a_K\to\infty$, $b_K/\sqrt K\to0$, and total mass tends to $m>0$. The global minimum tends to $6m+4w$. The same six contacts in the proof cost $1-o(1)$ uniformly across the slow band. The explicit recovery construction in that proof also works uniformly. The strict separation thus persists for a continuum of interaction ranges.

### The equal-weight transition

For equal weights the critical formula admits an exact first-order transition. If $J(c)=4+\min_{s\ge0}(4e^{-s}+4e^{cs^2})$, the optimum is $\min(J(c),10)$. A unique crossing occurs at $c_*=0.1277363012\ldots$. To its left a finite equal-depth pair wins. To its right the optimal product of the two scaled depths tends to zero while one depth diverges. The left slope at the crossing is approximately $5.7294$, and the right slope is zero. An open parameter region with unequal finite depths also occurs at other weights. [Derivation of the equal-weight threshold](EQUAL-WEIGHTS.md) · [Unequal-depth regime](TWO-SCALE.md)

## Relation to earlier results

Schwartz proved the Coulomb five-electron case and later established a bifurcation for *individual* Riesz powers. His reductions include two unequal latitudes and selected combinations of auxiliary polynomial potentials. Bondarenko, Hardin and Saff identified the square-pyramid limit and the coefficient four, with unordered pairs, for the large-exponent single Riesz potential. Zlatanov obtained the corresponding single-Gaussian coefficient using a communication problem. [Schwartz, five electrons](https://doi.org/10.1080/10586458.2013.766570) · [Schwartz, phase transition](https://arxiv.org/abs/2301.05090) · [Bondarenko, Hardin and Saff](https://arxiv.org/html/1212.6211) · [Zlatanov, Thm. 5](https://arxiv.org/html/2608.25805v1)

Kryvonos, Liehr and Taylor used a positive mixture of repulsions and varied the heights of opposite pairs to disprove the eight-point square-antiprism conjecture in 2026. For five points, Theorem 1 gives a uniform energy gap against both conjectured families, and Theorem 2 determines the two-scale limiting minimum over all configurations. [Eight-point paper, §8](https://arxiv.org/html/2609.22077v1) · [Research record](RESEARCH_LOG.md)

## Reproducibility and use of AI

The repository contains the rational Gram matrix, an independent exact-arithmetic checker, the figure generator, Lean sources, and compiler transcripts. [Verification guide](verification/README.md)

OpenAI Codex assisted with the literature search, construction of candidates, derivation and drafting of proofs, generation of the verification programs and figures, and execution of the checks.

## Appendix A. Proof of the two-scale limit

Let $X=(x_1,\ldots,x_5)\in(S^2)^5$, $g_{ij}=x_i\cdot x_j$, and $E_t(X)=\sum_{i<j}\exp(tg_{ij})$. All pairs are unordered. Suppose $p\to\infty$, $K/p^2\to c\in(0,\infty)$, and $w>0$ is fixed. Then

$$
\lim\min_X\{E_p(X)+wE_K(X)\}
=4+\inf_{a,b\ge0}\{2e^{-a}+2e^{-b}+4w e^{cab}\}. \tag{1}
$$

If $2wc\ge1$, the right-hand side equals $6+4w$. In this parameter range the limiting energy is strictly below the limiting minimum over the triangular bipyramid and the entire square-pyramid family.

### Compactness and the two possible contact structures

A bounded-energy sequence satisfies $g_{ij}\le\epsilon=C/K$ for a fixed $C>0$. Pass to a subsequence on which all five points converge. Their limiting Gram matrix has unit diagonal and nonpositive off-diagonal entries. The five lifted vectors $(x_i,1)$ in $\mathbb R^4$ have a nontrivial dependence with coefficients summing to zero. The positive and negative supports give two expressions for the same vector $v$ with positive weights. Taking the scalar product of the two expressions gives $\|v\|^2\le0$, since the supports are disjoint. Each support thus has a strictly positive dependence and contains at least two indices. At least one has size two, giving an antipodal pair by unit length. Each other point is perpendicular to this pair by the two opposite scalar-product inequalities. The other support is either another antipodal pair, leaving an orthogonal singleton, or a triple whose positive coefficients place zero in the interior of its planar triangle. This exhausts all limits. [Coordinate proof and formal classification](verification/gram-classification.md)

In the first case the limit consists of a centered antipodal pair normal to a planar triple whose triangle contains the origin in its relative interior. For configurations along the sequence, let $h n$ be the perpendicular foot of zero on the affine plane of the triple $y_1,y_2,y_3$, where the unit normal $n$ is oriented consistently. The foot has positive barycentric coordinates $\lambda_j$ bounded below uniformly by continuity from the limiting nondegenerate triangle. Both pair points $x_\pm$ satisfy $h\langle x_\pm,n\rangle\le\epsilon$ by barycentric averaging, and $\langle x_\pm,n\rangle$ converge to opposite signs of modulus one. Thus $|h|=O(\epsilon)$. In either row, $\sum_j\lambda_j\langle x_\pm,y_j\rangle\ge-O(\epsilon)$ and all three inner products are $\le\epsilon$, so all six are $O(\epsilon)$. They each contribute $1+o(1)$ to $E_p$.

For the hard energy put $U=(x_++x_-)/2=o(1)$. By Jensen first over signs and then over the triangle,

$$
\sum_{\pm,j}e^{K\langle x_\pm,y_j\rangle}
\ge 2\sum_j e^{K\langle U,y_j\rangle}
\ge\frac{2}{\max_j\lambda_j}e^{K\langle U,hn\rangle}.
$$

At the limit, $\sum_j\lambda_j y_j=0$ implies $\lambda_i\le1-\lambda_i$ by the triangle inequality. The inequality is strict since the other two limiting vectors are distinct and noncollinear. The hard energy therefore has lower limit strictly greater than $4$ in this case. In particular the combined energy exceeds $6+4w$ in the limit, while the right-hand side of (1) is at most $6+4w$ by taking $a\to\infty$, $b=a^{-2}$.

### Control near the square-pyramid limit

In the second case write the four points as $U\pm u,V\pm v$ and the singleton as $z$. Then $U,V=o(1)$ and $U\perp u$, $V\perp v$ exactly. Let $n$ be the unit normal to the span of $u,v$ pointing toward $z$, and split vectors into their $n$ and transverse components. Thus $z_n\to1$, $z_T=o(1)$, and $u,v$ tend to an orthonormal pair. Write $m=U\cdot V$, $D=\epsilon-m\ge0$. Averaging the four inequalities $(U\pm u)\cdot(V\pm v)\le\epsilon$ in either sign gives $|U\cdot v|,|V\cdot u|\le D$. Together with the exact orthogonalities and uniformly conditioned transverse basis this implies $\|U_T\|,\|V_T\|=O(D)$. Also $D=o(1)$.

Put $x=U_n$, $y=V_n$. The pole inequalities $U\cdot z,V\cdot z\le\epsilon$ imply

$$
x,y\le O(\epsilon)+o(D).
$$

Since $x,y=o(1)$, $xy\ge-o(\epsilon+D)$. Consequently $m=xy+U_T\cdot V_T\ge-o(\epsilon+D)-O(D^2)$, which gives $D=O(\epsilon)$ after absorption. We now have $x,y\le O(\epsilon)$, $m=O(\epsilon)$, $xy=O(\epsilon)$ and $xy\ge-o(\epsilon)$. Each of the four mixed inner products is $O(\epsilon)$, since they all have upper bound $\epsilon$ and mean $m=O(\epsilon)$. Their slow contributions sum to $4+o(1)$, while their hard contributions sum to at least $4e^{Km}$ by Jensen.

Define $a=-p x$ and $b=-p y$ along the sequence. Their negative parts are $O(p/K)=o(1)$, their product is bounded, and $ab\ge-o(1)$. Furthermore

$$
Km=(K/p^2)ab+O(K\epsilon^2),\qquad
pU\cdot z=-a z_n+O(p\epsilon),\quad pV\cdot z=-b z_n+O(p\epsilon).
$$

For finite limits of $a,b$, Jensen on each pole pair gives the slow contribution at least $2e^{-a}+2e^{-b}$ in addition to the four mixed terms. The hard mixed lower bound yields $4w e^{cab}$. In the notation on the right $a,b$ are the limiting values. If one tends to positive infinity, the other tends to zero, $Km\ge-o(1)$, and the limiting energy is at least $6+4w$. Passing to further subsequences accounts for every bounded-energy sequence, proving the lower bound.

### Recovery and strict separation

For prescribed finite $a,b\ge0$, set $\delta=\sqrt p/K$, $\xi=a/p+\delta$, $\eta=b/p+\delta$. Use the north pole and two azimuthally opposite pairs at respective latitudes $-\xi,-\eta$, with their horizontal directions mutually orthogonal. The four mixed correlations are $\xi\eta$, the four pole correlations are $-\xi,-\xi,-\eta,-\eta$, and both opposed-pair correlations tend to $-1$. One has $p\delta\to0$, $K\delta\to\infty$, $p\xi\eta\to0$ and $K\xi\eta\to cab$. This gives the upper bound in (1), including when a limiting pole depth vanishes.

For $2wc\ge1$, use $e^{cab}-1\ge cab$ and $1-e^{-a}-e^{-b}<(1-e^{-a})(1-e^{-b})\le ab$. Every finite pair gives strictly greater than $6+4w$, and the above boundary sequence approaches that value. The triangular bipyramid has six orthogonal pairs and all its other pairs have fixed strictly negative correlations, so its limiting value is $6+6w$. The square pyramid with common base latitude $-s$ has four mixed correlations $s^2$, two opposite correlations $2s^2-1$ and four pole correlations $-s$. Any bounded-energy square-pyramid sequence satisfies $K s^2=O(1)$ and $-s\le C/K$, hence $ps$ is bounded with nonnegative limits. Jensen or the exact formula bounds its lower limit by

$$
4+\min_{a\ge0}\left(4e^{-a}+4w e^{ca^2}\right).
$$

This minimum is attained at finite $a$ and is strictly greater than $6+4w$ in the specified range. The recovery construction with $a=b$ shows the bound is exact for the limiting square-pyramid minimum.

### An interior phase with distinct nonzero depths

Take $c=10$, $w=1/1000$. In the braced part $F$ of (1) the trial $a=1/20,b=4$ gives

$$
F=2e^{-1/20}+2e^{-4}+e^2/250
<40/21+1/25+8/250<2.
$$

The escaping boundary gives $2+1/250>2$ and configurations with either depth identically zero give at least this boundary value. Each square with $a=b=s$ has $F=4e^{-s}+e^{10s^2}/250>2$. For $s\le2/3$, use $e^{2/3}<2$. For $2/3\le s\le4/5$, the bound $16/9+64/250>2$ follows from $e^{4/5}<9/4$ and $e^{40/9}>64$. For $s\ge4/5$, use $e^{32/5}>500$. These elementary constants, as well as $e^4>50$ and $e^2<8$ used above, follow from Taylor sums. For example, for $0<x\le2$, truncate after degree eight and bound the positive tail by $(x^9/9!)/(1-x/10)$. For lower bounds truncate after degree twelve. As a result, each minimizing unordered depth pair in (1) has two finite, positive, unequal entries. The strict separations persist in an open neighborhood of $(c,w)=(10,1/1000)$. For the square lower envelope this follows from continuity of its minimizing value, since its minimizers stay bounded uniformly on compact subsets of positive parameter values. This gives symmetry breaking inside the finite limiting parameter space.

### A one-dimensional evaluation of the limiting functional

For fixed $u=ab>0$, the minimum of $e^{-a}+e^{-b}$ at fixed $u$ equals $2e^{-\sqrt u}$ if $u\ge1$. If $0<u<1$ it is attained by a unique unordered asymmetric pair,

$$
a=\frac{x e^{-x}}{\sinh x},\qquad b=\frac{x e^x}{\sinh x},
\qquad \frac{x}{\sinh x}=\sqrt u,\quad x>0.
$$

Indeed, use $a=\sqrt u e^{-v}, b=\sqrt u e^v$. At an unequal critical pair $a e^{-a}=b e^{-b}$ implies $b-a=\log(b/a)=2v$, giving the displayed formula. Since $x/\sinh x$ decreases from one to zero there is exactly one positive critical value when $u<1$. The second derivative at $v=0$ is $2\sqrt u(\sqrt u-1)e^{-\sqrt u}$. The derivative is positive as $v\to+\infty$, because it equals $a e^{-a}-b e^{-b}$. These signs settle all cases, including $u=1$ by continuity. At $u=0$ the infimum is one. Calling the resulting function $Q(u)$, the right-hand side of (1) is $4+\inf_{u\ge0}\{2Q(u)+4w e^{cu}\}$. This formula gives the exact plateau threshold $w_*(c)=\sup_{u>0}(1-Q(u))/(2(e^{cu}-1))$, with plateau for $w\ge w_*(c)$.

### Other normalized kernels

#### Widely separated and comparable scales

If $K/p^2\to\infty$, the preceding geometry at $\epsilon=C/K$ still applies. In the $(2,3)$ case six slow terms tend to one and the hard lower limit exceeds four. In the $(2,2,1)$ case the four mixed terms tend to one at the slow scale. Since $|xy|=O(1/K)$, at least one absolute normal component, say $|x|$, is $O(1/\sqrt K)$. Its two pole products are individually bounded above by $\epsilon$. Their mean is $U\cdot z=O(1/\sqrt K)$, so each is at least $-O(1/\sqrt K)$. These two slow terms also tend to one. The hard energy is at least $4-o(1)$ by Jensen on the four mixed products and $Km\ge-o(1)$. This proves the global lower bound $6+4w$. For recovery take depths $\eta=p^{-1/2}$ and $\xi=p^{1/4}/K$. Both hard pole terms at each depth vanish, $K\xi\eta\to0$, $p\xi\to0$ and $p\eta\to\infty$. Substitution gives equality in the limit. For any square with bounded energy its common depth is $O(1/\sqrt K)$, forcing four slow pole terms. Its cost is at least $8+4w-o(1)$ and depths $K^{-3/4}$ attain this limit. The bipyramid costs $6+6w+o(1)$.

Equality excludes type $(2,3)$ by its strict hard lower bound. In type $(2,2,1)$ the four hard mixed terms have sum at least $4-o(1)$ and their mean exponent has lower limit at least zero. Since all other costs are nonnegative, equality requires their sum to tend to four. Strict convexity then gives $K g_{ij}\to0$ on each mixed link: along a further subsequence the four exponents are bounded and their average tends to zero. The other hard terms vanish. At the slow scale one pole pair has both scaled products tending to zero as shown above. Both slow terms for the second pole pair must vanish to attain the total six. The statements about the two pairs allow relabeling and passage to a subsequence.

Assume $K\ge p\to\infty$, as in Theorem 2. If $K/p^2\to0$, apply the same compactness argument **separately** to each single energy with $t=p$ and $t=K$. In type $(2,3)$ its six mixed terms have lower limit greater than four by the barycentric estimate. In type $(2,2,1)$ their four core terms have sum at least $4e^{tm}\ge4-o(1)$ using $\epsilon=C/t$. No comparison of scales enters these single-energy bounds. For the upper bound choose the square depth $s=(p\sqrt K)^{-1/2}$. Then $ps\to\infty$, $Ks\to\infty$ and $Ks^2\to0$. The common square has limiting cost $4+4w$.

For the soft band in the main paper, for each configuration the six selected correlations are bounded below by $-O(1/\sqrt K)$ and above by $C/K$ after a subsequence. They contribute $1+o(1)$ uniformly in the slow exponent. In the recovery configuration use $\eta=a_K^{-1/2}$ and $\xi=a_K^{1/4}/K$. Then $K\xi\eta\to0$, $a_K\eta\to\infty$ and $b_K\xi\to0$. All ten terms have the required uniform limits across the band. Integrating against the positive mixing measure gives the claimed $6m+4w$.

#### Substituting the kernels

The same limit holds if either exponential $e^{tg}$ is replaced with $(1-g)^{-t}$ or $(1+g)^t$, using the extended value $+\infty$ at $g=1$ for the Riesz kernel. An energy bound still gives $g\le C/t$. Along any subsequence with $tg$ finite the logarithmic expansion gives the same limit as the exponential. When $tg\to-\infty$, all three kernels vanish, using $\log(1+g)\le g$ and $-\log(1-g)\le g/2$ for $-1\le g\le0$. Since each configuration has only ten pairs, the replacements preserve all lower bounds and all recovery energies. The polynomial interpretation applies for integer $t$.

## Appendix B. The equal-weight transition

Let $p\to\infty$, $K/p^2\to c>0$, and count unordered pairs of five points on the unit sphere. Give both pair energies $\sum_{i<j}\exp(p\,x_i\cdot x_j)$ and $\sum_{i<j}\exp(K\,x_i\cdot x_j)$ weight one. The critical-scale theorem expresses the limiting minimum as

$$
G(c)=4+\inf_{a,b\ge0}\{2e^{-a}+2e^{-b}+4e^{cab}\}.
$$

The variables $a,b$ give the two depths below the equator, scaled by $p$. Their equality describes a square pyramid in the recovery construction. [Critical-scale theorem](TWO-SCALE.md)

**Theorem.** Write $J(c)=4+\min_{s\ge0}(4e^{-s}+4e^{cs^2})$ for the limiting minimum among square pyramids. Then $G(c)=\min\{J(c),10\}$ for every $c>0$. There is a unique transition at $c_*=0.12773630123518\ldots$. The finite-depth minimizer below $c_*$ is the unique equal-depth pair. Above $c_*$, minimizing sequences escape with one depth tending to infinity, the other tending to zero, and their product tending to zero, after ordering the depths. At $c_*$ the unique finite pair and this escape both attain the limiting value. The left derivative of $G$ at $c_*$ is approximately $5.7294$ and its right derivative is zero.

### Reduction to the square and the escaping branch

Put $u=ab$ and let $Q(u)$ be the infimum of $e^{-a}+e^{-b}$ at fixed $u$. For $u=0$ its infimum is one. For $u>0$, put $a=\sqrt u\,e^{-x}$ and $b=\sqrt u\,e^x$, with $x\ge0$ after exchanging labels. The derivative with respect to $x$ is $ae^{-a}-be^{-b}$. An unequal stationary pair therefore satisfies $b-a=2x$, or

$$
a=\frac{xe^{-x}}{\sinh x},\qquad b=\frac{xe^x}{\sinh x},\qquad
\sqrt{u}=\frac{x}{\sinh x}.
$$

The function $x/\sinh x$ decreases strictly from one to zero. At the equal pair the second derivative is $2\sqrt u(\sqrt u-1)e^{-\sqrt u}$, and the first derivative is positive for sufficiently large $x$. Consequently $Q(u)=2e^{-\sqrt u}$ when $u\ge1$, and for $0<u<1$ the displayed unequal pair uniquely minimizes at fixed product. At $u=1$ the derivative is positive for every $x>0$, since it has no positive zero.

For $0<u<1$, at that unequal pair,

$$
Q'(u)=-e^{-a}/b,\qquad
\frac{d}{du}\log(-Q'(u))=\frac{1-u}{u(a+b-2)}>\frac12.
$$

For the first identity use $ae^{-a}=be^{-b}$ and differentiate $u=ab$. Differentiating the same stationarity equation gives $db/da=b(1-a)/(a(1-b))$, which yields the second identity. For the strict bound, the hyperbolic parametrization gives $a+b=2x\coth x>2$ and reduces the claim to $(\sinh x/x)^3>\cosh x$. The derivative of $3\log(\sinh x/x)-\log\cosh x$ has the sign of $H(x)=x(3+2\sinh^2x)-3\sinh x\cosh x$. Here $H(0)=0$ and $H'(x)=4\sinh x(x\cosh x-\sinh x)>0$ for $x>0$.

When $c\le1/2$, $-Q'(u)e^{-cu}$ is strictly increasing on $(0,1)$. The derivative of $2Q(u)+4e^{cu}$ has the sign of $2c-[-Q'(u)e^{-cu}]$. Any interior stationary point on this interval is therefore a strict maximum. The infimum comes from the endpoint $u=0$ or from $u\ge1$, where the pair is equal. It follows that $G(c)=\min\{J(c),10\}$.

When $c\ge1/2$, every finite pair satisfies

$$
1-e^{-a}-e^{-b}<(1-e^{-a})(1-e^{-b})
\le ab \le 2(e^{cab}-1).
$$

Consequently every finite pair has energy strictly above ten. Sending $a\to\infty$ with $b=a^{-2}$ yields ten in the limit. This proves the formula for the remaining parameter range.

### The crossing and its slopes

The square objective is strictly convex in $s$, has negative derivative at zero and diverges as $s\to\infty$. The unique minimizer $s(c)>0$ depends smoothly on $c$, and

$$
J'(c)=4s(c)^2e^{c s(c)^2}>0.
$$

The trial $s=c^{-1/4}$ and the constant lower bound eight give $J(c)\to8$ as $c\downarrow0$. The strict inequality above, together with attainment of the square minimum, gives $J(1/2)>10$. Hence $J$ crosses ten exactly once.

At the crossing set $q=e^{-s}$ and $v=e^{cs^2}$. Equality of energies and stationarity give $v+q=3/2$ and $2cs v=q$. Thus

$$
2(3/2-q)\log(3/2-q)+q\log q=0,\qquad
c_*=\frac{q}{-2\log q\,(3/2-q)}.
$$

On $0<q<1/2$ the left side has derivative $\log(q/(3/2-q)^2)-1<0$, positive limit at zero, and negative value at $1/2$. Its zero is unique. It lies below $1/3$, since $(7/6)^7<3$, so the square depth is $s(c_*)>\log 3>1$. Numerically,

$$
q=0.33063196894\ldots,\qquad s(c_*)=1.10674939850\ldots.
$$

One can enclose the zero between $0.33063196$ and $0.33063198$, yielding $0.12773629<c_*<0.12773632$. For example, in each logarithm write $z=(y-1)/(y+1)$ and use $2\sum_{j=0}^{23}z^{2j+1}/(2j+1)$ with absolute error at most $2|z|^{49}/(49(1-z^2))$. The left slope is $4s(c_*)^2(3/2-q)>0$. The plateau gives the zero right slope.

Finally, in a sequence escaping every compact subset with bounded energy, the products $ab$ stay bounded. One depth diverges and the other tends to zero along an ordered subsequence. Its limiting energy is at least ten; equality forces $ab\to0$ and this condition suffices. At the transition the only finite minimizer comes from the strictly convex square objective. Below the transition the escape is too expensive. Above it there is no finite minimizer, since the square objective stays strictly above ten and the unequal branch has no additional minimum.
