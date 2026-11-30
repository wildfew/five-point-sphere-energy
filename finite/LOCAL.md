# The stationary configuration, its seven-dimensional Hessian and the planar core

Each of the ten unordered pairs contributes $f(g)=(1-g)^{-10}+(1-g)^{-64}/3$, with $g$ its inner product. The local certificate uses integers on a $10^{-125}$ grid. The exterior subdivision uses a $2^{-68}$ grid. Both round interval operations outwards.

## Seven coordinates cover all low-energy configurations

Let $G=1/20$ and $T=8.037909620208755$. Every summand is positive and $f$ is strictly increasing. Rational evaluation gives $f(G)>T$. Thus $E\le T$ implies $g_{ij}<G$ for each pair.

The five augmented vectors $(v_i,1)\in\mathbb R^4$ have a nonzero linear dependence. The coefficients sum to zero. Isolating their positive and negative parts and normalizing their common total gives two convex combinations of disjoint supports that agree at the same vector $v$. The inner product of the two expressions gives $\|v\|^2<G$. Each support has at least two indices, since a singleton would give $\|v\|=1$. At least one has exactly two. For this pair $a,b$ and its weight $\lambda$,

$$
\|\lambda a+(1-\lambda)b\|^2=1-2\lambda(1-\lambda)(1-a\cdot b)\ge(1+a\cdot b)/2.
$$

Choose a farthest pair $A_\pm$. Its midpoint norm $u$ satisfies $u^2=(1+A_+\cdot A_-)/2\le(1+a\cdot b)/2<G$. Set $h=\sqrt{1-u^2}$. Align the coordinate axes with the midpoint and the difference to obtain $A_\pm=(u,0,\pm h)$. When $u=0$, any equatorial reference direction works. For the remaining three points let $Y_i=(r_i\cos\alpha_i,r_i\sin\alpha_i,z_i)$, where $r_i=\sqrt{1-z_i^2}$. Since both products $u r_i\cos\alpha_i\pm h z_i$ are below $G$, we have $h|z_i|<G+u$.

With $U=29/128$, $Z=29/100$, $Q=957/1000$, the rational comparisons in planar.py give

$$
u<U,\qquad |z_i|<(G+U)/\sqrt{1-U^2}<Z,\qquad r_i>\sqrt{1-Z^2}>Q.
$$

All projected angles are defined. For any two projected points,

$$
\cos(\alpha_i-\alpha_j)=\frac{g_{ij}-z_i z_j}{r_i r_j}
<\frac{G+Z^2}{1-Z^2}<\frac3{20}-\frac{(3/20)^3}{6}\le\sin(3/20).
$$

When the numerator is negative the positive upper bound holds immediately. Each of the three cyclic gaps is consequently greater than $L=\pi/2-3/20$. In increasing order $d_1\le d_2\le d_3$, one has $d_2\le(2\pi-d_1)/2<3\pi/4+3/40<\pi/2+7/8$. Choose the common endpoint of the two smaller gaps as the distinguished point. The projected directions are $\pi+t,\ \pi+t+(\pi/2+B),\ \pi+t-(\pi/2+C)$ modulo $2\pi$. Each of $B,C$ lies in $(-3/16,7/8)$. Reflection in the $xz$ plane sends $t$ to $-t$ and exchanges the gap labels, so $0\le t\le\pi<13/4$ suffices. This covers all possible ties between gaps and all ties between farthest pairs.

## Algebraic stationary point

Place one point at the north pole, two at azimuths $0,\pi$ and height $-x$, and two at azimuths $\pi/2,3\pi/2$ and height $-y$. The energy is

$$
P(x,y)=2f(-x)+2f(-y)+4f(xy)+f(2x^2-1)+f(2y^2-1).
$$

Let $G_1(x,y)=-2f'(-x)+4yf'(xy)+4xf'(2x^2-1)$. The gradient of $P$ is $(G_1(x,y),G_1(y,x))$. Its two rational equations and the following isolating square specify the configuration exactly.

Take a closed square of radius $10^{-66}$ about

$$
\begin{split}
x_0&=0.01773635988441848394452590586197207185316584174042031671522714427453396718368531,\\
y_0&=0.20153980794536047200104975101471431480121655919030113926538838624760551624939498.
\end{split}
$$

Put $D=\begin{pmatrix}0.00522112&-0.03439342\\-0.03439342&0.2639776\end{pmatrix}$. The certificate gives $\det D>0$, $d=\sup\|I-D\nabla^2P\|_\infty<10^{-5}$ on this square and $\|D\nabla P(x_0,y_0)\|_\infty+d\,10^{-66}<10^{-66}$. Hence $q\mapsto q-D\nabla P(q)$ is a strict contraction of this closed square into itself. Its unique fixed point is the unique zero of $\nabla P$ there. Clearing denominators gives rational polynomials. A unique real polynomial zero in a rational isolating box has real algebraic coordinates, by real closed field quantifier elimination.

Interval substitution yields

$$
803790962020875313012951505271505358533804735229541443381678\,10^{-59}
\le E_*\le803790962020875313012951505271505358533804735229541443381679\,10^{-59}<T .
$$

## Unrestricted local minimality

Fix the north pole and the azimuth of the first shallow point to remove three rotational degrees of freedom. The four remaining heights and the other three azimuths form independent smooth coordinates because all four base points lie away from both poles. The two members of each opposite-azimuth pair have equal height derivatives by reflection; their sum is the negative of the corresponding derivative of $P$. The angular derivative at each vertex vanishes because reflection in the meridian through that vertex preserves the locations of the other vertices as an unordered set and reverses its angular deviation. Therefore the critical point of $P$ is stationary in all seven coordinates.

For $v(z,\phi)=(r\cos\phi,r\sin\phi,z)$ we have $r'=-z/r,\ r''=-r^{-3}$. Differentiate each $g=v_i\cdot v_j$ by the product rule. Its Hessian contribution is $f''(g)\nabla g\nabla g^{\mathsf T}+f'(g)\nabla^2g$. For the complete seven-dimensional Hessian $H$ at the root, the successive pivots of interval Schur elimination on $H-1.5I$ have the strict lower bounds $674.145,674.145,6.101,0.714,3483.626,2259.996,2139.758$. The point is therefore a strict local minimum modulo rotations. The same formula proves $H>0.5I$ when all seven coordinates vary independently by at most $0.0002$ around the optimum. The regular triangular bipyramid at $x=0,y=1/2$ is also stationary by its symmetry, and its Hessian in this chart is greater than $0.1I$. Its energy exceeds $8.053$.

## The planar core used for the global search

In the farthest-pair frame, the stationary five points have $u=x,\ t=0,\ B=C=\arcsin y,\ z_i=0$. The farthest-pair criteria are $2x^2-1<2y^2-1,\ 2x^2-1<-y<-x<0<xy$. Take the pair at the shallower latitude for the anchors, align the positive midpoint axis with the old downward polar direction, and align the new $z$ axis with the anchor difference. The old north pole projects at angle $\pi$; the other two projections have cosine $y$. The planar energy $F$ has seven arguments, with multiplicities $1,2,2,2,1,1,1$:

$$
2u^2-1,\ -u\cos t,\ u\sin(t+B),\ u\sin(C-t),\ -\sin B,\ -\sin C,\ -\cos(B+C).
$$

Since $F(u,0,b,b)=P(u,\sin b)$ and $F(u,t,B,C)=F(u,-t,C,B)$, the $t$ derivative vanishes at $t=0,B=C$, the $B,C$ derivatives agree, and $\nabla P=0$ proves that all four planar derivatives vanish. Interval sine evaluation at rational endpoints proves $0.20292973349480<\arcsin y<0.20292973349500$.

On the entire closed convex core

$$
[0.016735,0.018737]\times[-0.005,0.005]\times[0.1979297,0.2079298]^2,
$$

the Hessian of $F$ is positive definite. Take the rational rows $e_u,e_t,(-0.128,0,1,1),(0,-0.764,1,-1)$ for an invertible matrix $R$. The checker verifies $R\nabla^2F R^{\mathsf T}-0.1I>0$ on five closed subboxes covering the core. Each matrix argument uses the chain rule above. Trigonometric range evaluation uses endpoint Taylor bounds with absolute derivative remainders on $[-1,1]$, including the value one for any cosine range spanning zero. This proves that the exhibited stationary point is the unique minimizer on the planar core.

## The three transverse variables on the whole core

Write $a_i=u\cos\alpha_i$, $b_{ij}=\cos(\alpha_i-\alpha_j)$, $h^2=1-u^2$. The original ten interactions have anchor products $r_i a_i\pm h z_i$ and triple products $r_i r_j b_{ij}+z_i z_j$, besides the unchanged anchor pair. For $v\pm s<1$, convexity of $f''$ gives

$$
f(v+s)+f(v-s)\ge2f(v)+f''(v)s^2.
$$

Indeed the second derivative of the left side as a function of $s$ is at least $2f''(v)$, and its first derivative vanishes at zero. Use this bound at $v=r_i a_i$, then apply the tangent inequality for $f$ at the inner products $a_i,b_{ij}$ of the planar projection. The radius defects satisfy $1-r_i=z_i^2/(1+r_i)\le z_i^2/(1+Q)$ and $1-r_ir_j\le(1-r_i)+(1-r_j)$. Hence

$$
E_{\rm full}-F\ge z^{\mathsf T}Kz,\qquad K_{ij}=f'(b_{ij})/2\quad(i\ne j),
$$
$$
K_{ii}=(1-u^2)f''(r_i a_i)
-\frac{2 f'(a_i)(a_i)_++\sum_{j\ne i} f'(b_{ij})(b_{ij})_+}{1+Q}.
$$

All $r_i$ range independently in $[Q,1]$ throughout the certified core. Using the actual slopes $f'(b_{ij})$, the verifier encloses every entry of this matrix and checks positivity of $K-100I$ on the entire core at once. The lower bounds on its successive Schur pivots are $395.122,\ 1712.074,\ 1712.074$. Thus $E_{\rm full}\ge F+100\sum_i z_i^2$ throughout the core for every feasible transverse deviation. Equality with the exhibited energy there forces all $z_i=0$ and then all four planar coordinates equal their unique minimizing values. Proving that the full sphere has this same unique orbit of minimizers additionally requires excluding the complement of the core.

From this directory, run `python verify.py` with Python 3 to reproduce the certificates, including the subdivision check that excludes the complement of the core. To run just that exterior check, use `python global_check.py`. Both commands use the standard library. For the independent numerical search, install NumPy and SciPy and run `python search.py --starts 600 --seed 113005`. The recorded run returned the exhibited point from 458 starts and the triangular bipyramid from 142. [Verification runner](verify.py) · [Exterior certificate](global_check.py) · [Numerical search](search.py) · [Recorded results](search.json)
