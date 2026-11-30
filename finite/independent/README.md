# Global ground state of a fixed two-power potential

We use $f(g)=(1-g)^{-10}+(1-g)^{-64}/3$ and sum over unordered pairs of unit vectors in three dimensions. For this potential there is one global minimizing orbit. A representative consists of the north pole and two pairs of points with opposite horizontal directions, with the horizontal axes of the two pairs perpendicular. The respective vertical coordinates are $-x$ and $-y$, where $x=0.01773635988441848\ldots$ and $y=0.20153980794536047\ldots$. The energy is $8.037909620208753130129515\ldots$.

## Euclidean geometry

A rational two-latitude trial has energy less than $T=8.038$. It suffices to consider configurations below $T$. Because $f(1/20)>T$ and the other terms are positive, every pair has scalar product less than $G=1/20$.

Append a coordinate equal to one to each of the five vertices and take a nonzero linear dependence in four dimensions. Its positive and negative coefficients, normalized separately to sum to one, give two disjoint supports having a common convex combination $w$. A singleton support is impossible by strict convexity of the Euclidean unit ball and distinctness of the vertices. One support has exactly two indices. Since $\lVert w\rVert^2$ is a convex combination of cross-support correlations, $\lVert w\rVert^2\le G$. The midpoint is the nearest point of a chord to the origin. Some chord therefore has midpoint of norm at most $\sqrt{G}$, and the longest chord also has this property.

Take as poles the endpoints of a longest chord, in coordinates $P_{\pm}=(m,0,\pm s)$, where $s=\sqrt{1-m^2}$ and $0\le m\le\sqrt{G}<9/40$. Write the three other points as $Y_i=(r_i\cos\theta_i,r_i\sin\theta_i,h_i)$ with $r_i=\sqrt{1-h_i^2}$. The cap on pole contacts gives

$$
s|h_i|\le G-mr_i\cos\theta_i,\qquad |h_i|<0.29,\qquad r_i>0.95.
$$

Hence $\cos(\theta_i-\theta_j)\le (G+0.29^2)/0.95^2<\cos(7\pi/16)$. Each of the three cyclic gaps lies between $7/32$ and $9/16$ turns. Name as the first vertex the one closest in azimuth to the negative midpoint axis. The largest cyclic gap bounds its distance from that axis by $9/32$ turns. Reflection places its azimuth $\theta$ in $[7/32,1/2]$ turns. The next two unwrapped azimuths are $\theta+d_1$ and $\theta+d_1+d_2$. There are four search variables $m,\theta,d_1,d_2$. Since the pole chord is the longest, every face correlation is at least $2m^2-1$. At $m=0$ the horizontal axis may be chosen arbitrarily.

## Bounds for the three free heights

Write $q_i=m\cos\theta_i$ and $c_{ij}=\cos(\theta_i-\theta_j)$. In a box let $u_i$ be a lower bound for $q_i$. Start with $R_i^{(0)}=0.95$ and set

$$
t_i=\min(u_i,R_i^{(0)}u_i),\qquad
H_i=\min\!\left(0.29,\frac{G-t_i}{0.97}\right),\qquad
R_i=1-0.52H_i^2 .
$$

A negative upper bound for $|h_i|$ excludes the box. The code can replace it by zero and apply the cap test. On every feasible box $|h_i|\le H_i$, $r_i\ge R_i$, and $t_i$ may be recomputed with the improved $R_i$. We use $1-r_i=h_i^2/(1+r_i)$ and $1-r_i r_j\le (1-r_i)+(1-r_j)$.

For $t\pm d<1$, the convergent binomial expansions give

$$
f(t+d)+f(t-d)\ge 2f(t)+f''(t)d^2 .
$$

Combining this inequality at $t=r_i q_i$, $d=s h_i$ with a supporting line for $f$ bounds the sum of the two pole interactions with vertex $i$. With $u=\min(u_i,G)$ that sum is at least

$$
2f(u)+\left[s^2 f''(t_i)-\frac{2f'(u)\max(u,0)}{1+R_i}\right]h_i^2 .
$$

For an edge, let $c\le c_{ij}$ be a lower bound on its projected cosine and $a=\min(c,G)$. The supporting line gives

$$
f(Y_i\cdot Y_j)\ge f(a)+f'(a)(c-a)+f'(a)h_i h_j
-f'(a)\max(c,0)\left(\frac{h_i^2}{1+R_i}+\frac{h_j^2}{1+R_j}\right).
$$

Bound each mixed height by $h_i h_j\ge -(z h_i^2+z^{-1}h_j^2)/2$ with positive rational $z$. The checker takes the better of two choices. The floating-point heuristic only chooses $z$. Every positive choice yields a valid rational inequality. Negative squared coefficients can be bounded using $H_i^2$. An independent bound sums the pole-pair Jensen estimates and the individual face terms with correlation bounded below by $\min(c,R_iR_jc)-H_iH_j$.

The same argument compares the energy to the **projected planar energy** $E_0$ obtained by setting all $h_i=0$. In the pole inequality keep $2f(q_i)$ and bound the loss coefficient using an upper bound for $\max(q_i,0)f'(q_i)$. In the face inequality keep $f(c_{ij})$ and use upper bounds for $f'(c_{ij})$ and $\max(c_{ij},0)$. When all three diagonal coefficients after Young's inequality are positive, $E\ge E_0$, with strict inequality unless all three heights vanish.

On those boxes the checker has an additional lower bound for $E_0$. Apply the supporting line at each midpoint correlation, rounded down to a representable reference. Accumulate all first-order coefficients of the four independent variables before taking absolute values. This retains cancellation between angular derivatives. For any angle increment $d$ in radians,

$$
\cos(\alpha+d)\ge\cos\alpha-d\sin\alpha-d^2/2 .
$$

For $m\cos\theta$ the additional mixed error is bounded by $|\Delta m|\,|\Delta\theta|$. The bound retains the radial factor $m$ in the angular Taylor remainder.

## Two planar symmetrizations

Express the angles in radians as $\theta_1=\pi+s_0$, $\theta_2=2\pi-\beta+t_0$ and $\theta_3=2\pi+\beta+t_0$, where $2\beta=d_2$. The two pole contacts with vertex one sum to at least $2f(-m)$. For $m>0$, equality forces $s_0=0$ in the angular chart. The contacts with the other two vertices sum to

$$
2F(\beta-t_0)+2F(\beta+t_0),\qquad F(v)=f(m\cos v).
$$

The two edges from vertex one to the other vertices contribute $H(\beta-t_0+s_0)+H(\beta+t_0-s_0)$, where $H(v)=f(-\cos v)$. The checker uses the endpoint intervals to certify $F''>0$ and $H''>0$ on each interpolation segment. For $F$, the condition is

$$
m\sin^2 v\, f''(m\cos v)>\cos v\, f'(m\cos v),\qquad m>0 .
$$

For $H$, if $v\in[\pi/4,3\pi/4]$, the bound $f''(-\cos v)/f'(-\cos v)\ge 11/(1+\cos v)\ge 11/2$ gives $H''>0$. The two Jensen inequalities give energy at least that at $t_0=s_0=0$. Equality forces both zero. This symmetrized configuration is the two-latitude family $P(m,\cos\beta)$, with the first triangle vertex serving as the north pole.

## Integer checker

The initial box covers the entire four-dimensional range from the geometric argument. The checker discards a box when its correlations contradict the caps or the longest-chord condition, when its energy lower bound is at least $8.038$, or when the simultaneous strict projection and angular symmetrizations above apply. Integer bisection subdivides the remaining boxes with overlapping endpoints. Each interval value is rounded outward. Cosine bounds use monotonicity on quadrants, Machin's formula for $\pi$, and upper and lower alternating Taylor sums of degrees 16 and 18. Kernel table values and derivatives use exact fractions. The arbitrary-precision integer replay exhausts **91,359 boxes**. The last nonempty level is depth 30. [Complete checker](cover.py) · [Arbitrary-precision replay](reduction-bigint.txt)

## Unique two-latitude minimum

In the symmetric family the objective is

$$
P(x,y)=2f(-x)+2f(-y)+4f(xy)+f(2x^2-1)+f(2y^2-1).
$$

The chart gives $0\le x\le 9/40$ and $-1/4\le y\le 4/5$. At a global minimizer the original configuration was already symmetric, so the longest-chord condition implies $x\le |y|$. Using the scalar supporting lines of $f$ at the center $(x_0,y_0)$ of a rectangle with half-widths $r,s$ gives

$$
P(x,y)\ge P(x_0,y_0)-|P_x(x_0,y_0)|r-|P_y(x_0,y_0)|s-4f'(x_0 y_0)rs.
$$

The bound retains the mixed remainder and drops two positive squares from the opposed-pair terms. Exact rational evaluation covers **6,299 rectangles**, excluding all candidates outside $[0.01755,0.01792]\times[0.2011,0.2020]$. On this last rectangle monotonicity of the derivatives of $f$ and the two-dimensional determinant criterion give $\nabla^2P\succeq I$. A global minimizer exists by compactness of the product of spheres and divergence at collisions. Since the remaining rectangle lies inside the smooth two-latitude parameter domain, the minimizer is stationary. Strong convexity proves uniqueness there. A rational approximation $v$ to its coordinates gives the enclosures

$$
P(v)-\frac{\lVert\nabla P(v)\rVert^2}{2}\le\min P\le P(v),\qquad
\lVert v-v_\ast\rVert\le\lVert\nabla P(v)\rVert .
$$

Newton iteration chooses the rational test point. The inequalities, rectangle cover and derivative bounds use exact fractions. [Rational checker](symmetric.py) · [Reproduced enclosures](symmetric-output.txt)

## Reproduction

In PowerShell, from this directory, run

```powershell
$env:PROOF_BIGINT = '1'
python cover.py --target 8.038 --reduce
python symmetric.py
```

The four-dimensional program requires NumPy. The two-dimensional program uses the Python standard library. Both scripts require Python assertions to be enabled.
