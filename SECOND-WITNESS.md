# Two repulsive power laws break the five-point spherical energy dichotomy

## Abstract

Ballinger, Blekherman, Cohn, Giansiracusa, Kelly, and Schürmann proposed that every completely monotonic potential of squared distance on the unit sphere has a five-particle ground state that is either the regular triangular bipyramid or a square pyramid of some height. Cohn restated the assertion as Conjecture 3.1 in his 2010 International Congress lecture. We disprove it with a positive sum of two inverse power laws. Ten explicitly given pairwise inner products certify an energy below $117/10$. Every square pyramid has energy at least $59/5$, and the triangular bipyramid has energy above $12$. A separation of interaction scales selects different latitudes for two opposite pairs of particles.

## Statement

Let $K=10^6$. Use the pair potential

$$
V(s)=(2/s)^{20}+(2/s)^K,\qquad s=\lVert u-v\rVert^2>0 .
$$

For $p>0$, $(-1)^j (d/ds)^j (2/s)^p=2^p(p)_j s^{-p-j}>0$ for all integers $j\ge0$, with the rising factorial $(p)_0=1$. Thus $V$ is strictly completely monotonic throughout the positive half-line. In inner-product coordinates the two contributions are $H_p(t)=(1-t)^{-p}$, since $s=2(1-t)$. All energies below sum over unordered pairs.

Put $x=-1/K$, $y=-1/8$. Take the north pole together with the four points

$$
(\pm\sqrt{1-x^2},0,x),\qquad(0,\pm\sqrt{1-y^2},y).
$$

**Theorem.** This configuration has energy less than $117/10$. Every sphere-inscribed square pyramid with an apex equidistant from its base vertices has energy at least $59/5$. The regular triangular bipyramid has energy strictly above $12$. Consequently neither conjectured type is a ground state for this potential.

### The witness

The pairwise inner products and multiplicities are $x$ twice, $y$ twice, $2x^2-1$ once, $2y^2-1$ once, and $xy$ four times. The following upper bounds apply to each term individually.

| Inner product | Multiplicity | $H_{20}$ | $H_K$ |
|---|---:|---:|---:|
| $x$ | $2$ | $1$ | $4/9$ |
| $y$ | $2$ | $1/10$ | $1/1000$ |
| $2x^2-1$, $2y^2-1$ | $1$ each | $1/1000$ | $1/1000$ |
| $xy$ | $4$ | $1001/1000$ | $8/7$ |

For $x$, Bernoulli's inequality gives $(1+1/K)^{K/2}\ge3/2$. For $y$, use $(8/9)^{20}<1/10$ and $(8/9)^{100}<1/1000$, with $K\ge100$. Each opposite-pair inner product is below $-9/10$, and $(10/19)^{20}<1/1000$. Finally, $(1-xy)^p\ge1-p/(8K)$ for $p=20,K$. Reciprocation gives the displayed bounds. Counting the ten pairs yields

$$
E\le2(1+4/9)+2(1/10+1/1000)+4/1000+
4(1001/1000+8/7)<117/10 .
$$

### Excluding both proposed families

Six pairs of the triangular bipyramid have zero inner product. Each gives $H_{20}(0)+H_K(0)=2$. Its remaining four pairs have positive energy.

A square pyramid with apex the north pole has common base latitude $z\in(-1,1)$. Its four apex-to-base inner products equal $z$ and its four adjacent base inner products equal $z^2$. The other two inner products equal $2z^2-1$. For $-1<t<1$, the scalar tangent bound

$$
H_p(t)\ge 1+pt
$$

follows from convexity, or from Bernoulli's inequality applied to $(1-t)^{-1}=1+t/(1-t)$, since $t/(1-t)-t=t^2/(1-t)\ge0$. Consequently $H_{20}(z^2),H_K(z^2)\ge1$. If $|z|\le1/400$, then $H_{20}(z)\ge19/20$. Just these twelve contributions give $8+4(19/20)=59/5$. If $|z|\ge1/400$, then $H_K(z^2)\ge1+10^6/400^2=29/4$, so the four adjacent base pairs already give at least $29$. Rotating a configuration changes none of these inner products. The potential diverges at collisions, so compactness of the product of five spheres gives a collision-free global minimizer.

## Where the witness comes from

For the same five-point construction with $x=-c/K$ and $y=-a$ fixed, $0<a<1/\sqrt2$ and $c>0$, the short-range energy tends to $2e^{-c}+4e^{ac}$ as $K\to\infty$. The two pairs between the north pole and latitude $x$ move apart while four cross-latitude pairs become slightly closer. The second interaction suppresses the alternative of moving both latitudes to zero. At the parameters above this tradeoff lowers the energy below both proposed families. The finite inequalities prove the assertion without taking a limit.

## Literature and scope

The original proposal appears in the five-point discussion in Ballinger et al., *Experimental study of energy-minimizing point configurations on spheres*, Experimental Mathematics 18 (2009), originally circulated in 2006. Cohn stated it separately as Conjecture 3.1 in *Order and disorder in energy minimization*, Proceedings of the International Congress of Mathematicians, Hyderabad 2010, vol. IV, p. 2429. [Ballinger et al.](https://arxiv.org/abs/math/0611451) [Cohn, ICM lecture](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM2010.4/ICM2010.4.pdf)

The five-particle Coulomb theorem and the transition near Riesz exponent $15.048$ concern individual inverse power laws. The present potential mixes two positive powers. The mechanism also has a recent eight-point analogue: Kryvonos, Liehr, and Taylor disprove the separate Cohn–Woo square-antiprism conjecture by mixing two interaction scales. [Schwartz, Coulomb theorem](https://doi.org/10.1080/10586458.2013.766570) [Schwartz, Riesz transition](https://arxiv.org/abs/1610.03303) [Kryvonos–Liehr–Taylor](https://arxiv.org/abs/2609.22077)

The theorem excludes both conjectured ground-state families. It leaves the exact geometry and uniqueness of the minimizer of $V$ open.
