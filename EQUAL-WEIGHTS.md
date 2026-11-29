# An exact transition for two equally weighted repulsions

Let $p\to\infty$, $K/p^2\to c>0$, and count unordered pairs of five points on the unit sphere. Give both pair energies $\sum_{i<j}\exp(p\,x_i\cdot x_j)$ and $\sum_{i<j}\exp(K\,x_i\cdot x_j)$ weight one. The critical-scale theorem expresses the limiting minimum as

$$
G(c)=4+\inf_{a,b\ge0}\{2e^{-a}+2e^{-b}+4e^{cab}\}.
$$

The variables $a,b$ give the two depths below the equator, scaled by $p$. Their equality describes a square pyramid in the recovery construction. [Critical-scale theorem](TWO-SCALE.md)

**Theorem.** Write $J(c)=4+\min_{s\ge0}(4e^{-s}+4e^{cs^2})$ for the limiting minimum among square pyramids. Then $G(c)=\min\{J(c),10\}$ for every $c>0$. There is a unique transition at $c_*=0.12773630123518\ldots$. The finite-depth minimizer below $c_*$ is the unique equal-depth pair. Above $c_*$, minimizing sequences escape with one depth tending to infinity, the other tending to zero, and their product tending to zero, after ordering the depths. At $c_*$ the unique finite pair and this escape both attain the limiting value. The left derivative of $G$ at $c_*$ is approximately $5.7294$ and its right derivative is zero.

## Reduction to the square and the escaping branch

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

## The crossing and its slopes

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
