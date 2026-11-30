# The critical two-scale limit for five points

Let $X=(x_1,\ldots,x_5)\in(S^2)^5$, $g_{ij}=x_i\cdot x_j$, and $E_t(X)=\sum_{i<j}\exp(tg_{ij})$. All pairs are unordered. Suppose $p\to\infty$, $K/p^2\to c\in(0,\infty)$, and $w>0$ is fixed. Then

$$
\lim\min_X\{E_p(X)+wE_K(X)\}
=4+\inf_{a,b\ge0}\{2e^{-a}+2e^{-b}+4w e^{cab}\}. \tag{1}
$$

If $2wc\ge1$, the right-hand side equals $6+4w$. In this parameter range the limiting energy is strictly below the limiting minimum over the triangular bipyramid and the entire square-pyramid family.

## Compactness and the two possible contact structures

A bounded-energy sequence satisfies $g_{ij}\le\epsilon=C/K$ for a fixed $C>0$. Pass to a subsequence on which all five points converge. Their limiting Gram matrix has unit diagonal and nonpositive off-diagonal entries. The five lifted vectors $(x_i,1)$ in $\mathbb R^4$ have a nontrivial dependence with coefficients summing to zero. The positive and negative supports give two expressions for the same vector $v$ with positive weights. Taking the scalar product of the two expressions gives $\|v\|^2\le0$, since the supports are disjoint. Each support thus has a strictly positive dependence and contains at least two indices. At least one has size two, giving an antipodal pair by unit length. Each other point is perpendicular to this pair by the two opposite scalar-product inequalities. The other support is either another antipodal pair, leaving an orthogonal singleton, or a triple whose positive coefficients place zero in the interior of its planar triangle. This exhausts all limits. [Coordinate proof and formal classification](verification/gram-classification.md)

In the first case the limit consists of a centered antipodal pair normal to a planar triple whose triangle contains the origin in its relative interior. For configurations along the sequence, let $h n$ be the perpendicular foot of zero on the affine plane of the triple $y_1,y_2,y_3$, where the unit normal $n$ is oriented consistently. The foot has positive barycentric coordinates $\lambda_j$ bounded below uniformly by continuity from the limiting nondegenerate triangle. Both pair points $x_\pm$ satisfy $h\langle x_\pm,n\rangle\le\epsilon$ by barycentric averaging, and $\langle x_\pm,n\rangle$ converge to opposite signs of modulus one. Thus $|h|=O(\epsilon)$. In either row, $\sum_j\lambda_j\langle x_\pm,y_j\rangle\ge-O(\epsilon)$ and all three inner products are $\le\epsilon$, so all six are $O(\epsilon)$. They each contribute $1+o(1)$ to $E_p$.

For the hard energy put $U=(x_++x_-)/2=o(1)$. By Jensen first over signs and then over the triangle,

$$
\sum_{\pm,j}e^{K\langle x_\pm,y_j\rangle}
\ge 2\sum_j e^{K\langle U,y_j\rangle}
\ge\frac{2}{\max_j\lambda_j}e^{K\langle U,hn\rangle}.
$$

At the limit, $\sum_j\lambda_j y_j=0$ implies $\lambda_i\le1-\lambda_i$ by the triangle inequality. The inequality is strict since the other two limiting vectors are distinct and noncollinear. The hard energy therefore has lower limit strictly greater than $4$ in this case. In particular the combined energy exceeds $6+4w$ in the limit, while the right-hand side of (1) is at most $6+4w$ by taking $a\to\infty$, $b=a^{-2}$.

## Control near the square-pyramid limit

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

## Recovery and strict separation

For prescribed finite $a,b\ge0$, set $\delta=\sqrt p/K$, $\xi=a/p+\delta$, $\eta=b/p+\delta$. Use the north pole and two azimuthally opposite pairs at respective vertical coordinates $-\xi,-\eta$, with their horizontal directions mutually orthogonal. The four mixed correlations are $\xi\eta$, the four pole correlations are $-\xi,-\xi,-\eta,-\eta$, and both opposed-pair correlations tend to $-1$. One has $p\delta\to0$, $K\delta\to\infty$, $p\xi\eta\to0$ and $K\xi\eta\to cab$. This gives the upper bound in (1), including when a limiting pole depth vanishes.

For $2wc\ge1$, use $e^{cab}-1\ge cab$ and $1-e^{-a}-e^{-b}<(1-e^{-a})(1-e^{-b})\le ab$. Every finite pair gives strictly greater than $6+4w$, and the above boundary sequence approaches that value. The triangular bipyramid has six orthogonal pairs and all its other pairs have fixed strictly negative correlations, so its limiting value is $6+6w$. The square pyramid with base height $-s$ has four mixed correlations $s^2$, two opposite correlations $2s^2-1$ and four pole correlations $-s$. Any bounded-energy square-pyramid sequence satisfies $K s^2=O(1)$ and $-s\le C/K$, hence $ps$ is bounded with nonnegative limits. Jensen or the exact formula bounds its lower limit by

$$
4+\min_{a\ge0}\left(4e^{-a}+4w e^{ca^2}\right).
$$

This minimum is attained at finite $a$ and is strictly greater than $6+4w$ in the specified range. The recovery construction with $a=b$ shows the bound is exact for the limiting square-pyramid minimum.

## An interior phase with distinct nonzero depths

Take $c=10$, $w=1/1000$. In the braced part $F$ of (1) the trial $a=1/20,b=4$ gives

$$
F=2e^{-1/20}+2e^{-4}+e^2/250
<40/21+1/25+8/250<2.
$$

The escaping boundary gives $2+1/250>2$ and configurations with either depth identically zero give at least this boundary value. Each square with $a=b=s$ has $F=4e^{-s}+e^{10s^2}/250>2$. For $s\le2/3$, use $e^{2/3}<2$. For $2/3\le s\le4/5$, the bound $16/9+64/250>2$ follows from $e^{4/5}<9/4$ and $e^{40/9}>64$. For $s\ge4/5$, use $e^{32/5}>500$. These elementary constants, as well as $e^4>50$ and $e^2<8$ used above, follow from Taylor sums. For example, for $0<x\le2$, truncate after degree eight and bound the positive tail by $(x^9/9!)/(1-x/10)$. For lower bounds truncate after degree twelve. As a result, each minimizing unordered depth pair in (1) has two finite, positive, unequal entries. The strict separations persist in an open neighborhood of $(c,w)=(10,1/1000)$. For the square lower envelope this follows from continuity of its minimizing value, since its minimizers stay bounded uniformly on compact subsets of positive parameter values. This gives symmetry breaking inside the finite limiting parameter space.

## A one-dimensional evaluation of the limiting functional

For fixed $u=ab>0$, the minimum of $e^{-a}+e^{-b}$ at fixed $u$ equals $2e^{-\sqrt u}$ if $u\ge1$. If $0<u<1$ it is attained by a unique unordered asymmetric pair,

$$
a=\frac{x e^{-x}}{\sinh x},\qquad b=\frac{x e^x}{\sinh x},
\qquad \frac{x}{\sinh x}=\sqrt u,\quad x>0.
$$

Indeed, use $a=\sqrt u e^{-v}, b=\sqrt u e^v$. At an unequal critical pair $a e^{-a}=b e^{-b}$ implies $b-a=\log(b/a)=2v$, giving the displayed formula. Since $x/\sinh x$ decreases from one to zero there is exactly one positive critical value when $u<1$. The second derivative at $v=0$ is $2\sqrt u(\sqrt u-1)e^{-\sqrt u}$. The derivative is positive as $v\to+\infty$, because it equals $a e^{-a}-b e^{-b}$. These signs settle all cases, including $u=1$ by continuity. At $u=0$ the infimum is one. Calling the resulting function $Q(u)$, the right-hand side of (1) is $4+\inf_{u\ge0}\{2Q(u)+4w e^{cu}\}$. This formula gives the exact plateau threshold $w_*(c)=\sup_{u>0}(1-Q(u))/(2(e^{cu}-1))$, with plateau for $w\ge w_*(c)$.

## Other normalized kernels

### Widely separated and comparable scales

If $K/p^2\to\infty$, the preceding geometry at $\epsilon=C/K$ still applies. In the $(2,3)$ case six slow terms tend to one and the hard lower limit exceeds four. In the $(2,2,1)$ case the four mixed terms tend to one at the slow scale. Since $|xy|=O(1/K)$, at least one absolute normal component, say $|x|$, is $O(1/\sqrt K)$. Its two pole products are individually bounded above by $\epsilon$. Their mean is $U\cdot z=O(1/\sqrt K)$, so each is at least $-O(1/\sqrt K)$. These two slow terms also tend to one. The hard energy is at least $4-o(1)$ by Jensen on the four mixed products and $Km\ge-o(1)$. This proves the global lower bound $6+4w$. For recovery take depths $\eta=p^{-1/2}$ and $\xi=p^{1/4}/K$. Both hard pole terms at each depth vanish, $K\xi\eta\to0$, $p\xi\to0$ and $p\eta\to\infty$. Substitution gives equality in the limit. For any square with bounded energy its common depth is $O(1/\sqrt K)$, forcing four slow pole terms. Its cost is at least $8+4w-o(1)$ and depths $K^{-3/4}$ attain this limit. The bipyramid costs $6+6w+o(1)$.

Equality excludes type $(2,3)$ by its strict hard lower bound. In type $(2,2,1)$ the four hard mixed terms have sum at least $4-o(1)$ and their mean exponent has lower limit at least zero. Since all other costs are nonnegative, equality requires their sum to tend to four. Strict convexity then gives $K g_{ij}\to0$ on each mixed link: along a further subsequence the four exponents are bounded and their average tends to zero. The other hard terms vanish. At the slow scale one pole pair has both scaled products tending to zero as shown above. Both slow terms for the second pole pair must vanish to attain the total six. The statements about the two pairs allow relabeling and passage to a subsequence.

Assume $K\ge p\to\infty$, as in Theorem 2. If $K/p^2\to0$, apply the same compactness argument **separately** to each single energy with $t=p$ and $t=K$. In type $(2,3)$ its six mixed terms have lower limit greater than four by the barycentric estimate. In type $(2,2,1)$ their four core terms have sum at least $4e^{tm}\ge4-o(1)$ using $\epsilon=C/t$. No comparison of scales enters these single-energy bounds. For the upper bound choose the square depth $s=(p\sqrt K)^{-1/2}$. Then $ps\to\infty$, $Ks\to\infty$ and $Ks^2\to0$. The common square has limiting cost $4+4w$.

For the soft band in the main paper, for each configuration the six selected correlations are bounded below by $-O(1/\sqrt K)$ and above by $C/K$ after a subsequence. They contribute $1+o(1)$ uniformly in the slow exponent. In the recovery configuration use $\eta=a_K^{-1/2}$ and $\xi=a_K^{1/4}/K$. Then $K\xi\eta\to0$, $a_K\eta\to\infty$ and $b_K\xi\to0$. All ten terms have the required uniform limits across the band. Integrating against the positive mixing measure gives the claimed $6m+4w$.

### Substituting the kernels

The same limit holds if either exponential $e^{tg}$ is replaced with $(1-g)^{-t}$ or $(1+g)^t$, using the extended value $+\infty$ at $g=1$ for the Riesz kernel. An energy bound still gives $g\le C/t$. Along any subsequence with $tg$ finite the logarithmic expansion gives the same limit as the exponential. When $tg\to-\infty$, all three kernels vanish, using $\log(1+g)\le g$ and $-\log(1-g)\le g/2$ for $-1\le g\le0$. Since each configuration has only ten pairs, the replacements preserve all lower bounds and all recovery energies. The polynomial interpretation applies for integer $t$.
