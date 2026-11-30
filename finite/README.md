# The unique ground state for five points on the unit sphere

Take any five distinct points on the unit sphere and let $g$ denote a pairwise inner product. Count each of the ten pairs once, using the same potential as the original witness of energy about 8.0407.

$$
E=\sum_{i<j} f(X_i\cdot X_j),\qquad
f(g)=(1-g)^{-10}+\tfrac13(1-g)^{-64}.
$$

**For this fixed potential the global minimum is $8.037909620208753130129515052715\ldots$, attained by a unique configuration up to proper rotation and relabeling.** The equations and rational isolating box below specify the value exactly. The result covers all five-point configurations on the unit sphere.

![Sphere and top views of the minimizing configuration](ground-state.png)

| Point | Unit-sphere coordinates (approximate) |
|---|---|
| Pole | $(0,0,1)$ |
| Shallower pair | $(\pm 0.999842698397,0,-0.017736359884)$ |
| Deeper pair | $(0,\pm 0.979480324363,-0.201539807945)$ |

Viewed from the north pole, the pairs lie on perpendicular diameters. The points within each pair have equal heights and opposite horizontal directions. The earlier witness placed the pairs at heights $-0.02$ and $-0.20$ and had energy $8.0406757550403887\ldots$. Moving the first pair a little toward the equator and the second pair a little south lowers the energy by $0.0027661348316356\ldots$. The configuration has a reflection symmetry, so its mirror image is also equivalent by a proper rotation and relabeling.

## Exact specification of the two depths

Let $a,b>0$ be the depths. The exact coordinates are $(0,0,1)$, $(\pm\sqrt{1-a^2},0,-a)$ and $(0,\pm\sqrt{1-b^2},-b)$. The ten inner products give

$$
P(a,b)=2f(-a)+2f(-b)+4f(ab)+f(2a^2-1)+f(2b^2-1).
$$

Take the unique root of $D(a,b)=D(b,a)=0$ in the isolating box below, where

$$
D(a,b)=-2f'(-a)+4b f'(ab)+4a f'(2a^2-1).
$$

The center begins at $a=0.017736359884418483944525905862\ldots$ and $b=0.201539807945360472001049751015\ldots$. The box has radius $10^{-66}$ in each coordinate. An interval contraction proves existence and uniqueness of the root. The exact rational center is given in the [local proof](LOCAL.md).

Interval substitution gives the rational enclosure

$$
803790962020875313012951505271505358533804735229541443381678\cdot10^{-59}
\ \le E_{\min}\le\
803790962020875313012951505271505358533804735229541443381679\cdot10^{-59}.
$$

## How the proof covers every configuration

1. **Choose search coordinates.** Set $U=8.037909621$ and $G=1/20$. The candidate energy is below $U$. Any configuration with energy at most $U$ has every pairwise inner product less than $G$, because $f(G)>U$. Lifting the five unit vectors by appending a coordinate $1$ makes them linearly dependent in four dimensions. Normalize the positive and negative coefficients separately to obtain two convex combinations with the same value $v$, where $\|v\|^2<G$. Each support has at least two points, and one has exactly two. The midpoint of the chord joining those two points has norm at most $\|v\|$. The farthest pair has the smallest chord-midpoint norm, so its midpoint norm $u$ is less than $\sqrt G$. Use this pair as anchors at $(u,0,\pm\sqrt{1-u^2})$. The three remaining points have transverse heights $|z_i|<0.29$ and horizontal radii $q_i=\sqrt{1-z_i^2}>0.957$.
2. **Cover every angle.** Choose the common endpoint of the two smaller cyclic gaps among the three projected points. After relabeling and reflection, the three angles can be written as $\pi+t,\;\pi+t+(\pi/2+B),\;\pi+t-(\pi/2+C)$. The gap bounds and their sum $2\pi$ give a covering box $0\le u\le29/128,\ 0\le t\le13/4,\ -3/16\le B,C\le7/8$. The projected angles and transverse heights account for all seven degrees of freedom. [Coordinate coverage and endpoint estimates](LOCAL.md)
3. **Bound all three transverse heights.** Write $h=\sqrt{1-u^2}$, $s_i=u\cos\theta_i$ and $c_{ij}=\cos(\theta_i-\theta_j)$. The anchor inner products are $q_i s_i\pm h z_i$. The other three inner products are $q_iq_jc_{ij}+z_i z_j$. Convexity of $f''$ gives $f(v+d)+f(v-d)\ge2f(v)+f''(v)d^2$. For each scalar interaction take a rational supporting line $\ell(s)=f(r)+f'(r)(s-r)$. The inequalities $1-q_i\le z_i^2/(1+0.957)$ and $1-q_iq_j\le(1-q_i)+(1-q_j)$ then give the sum of the supporting lines on the projection plus a quadratic lower bound in the three heights. All three heights can vary independently in this estimate.
4. **Check every box.** Bisect the four-dimensional covering box along its coordinates. The two children cover their parent, including their common boundary. The integer checker replays the subdivision and recomputes the certificate on every leaf. Of 148,333 leaves, 147,839 have energy strictly greater than $U$, 297 violate the farthest-chord or inner-product constraints, and 197 lie entirely in the core box. Interval arithmetic rounds outwards, and trigonometric bounds use Taylor remainders. The subdivision file specifies the bisections and the leaves on which to attempt each test. [Exterior checker](global_check.py) · [Subdivision tree](subdivision.zlib)
5. **Prove uniqueness in the core.** The core is $[.016735,.018737]\times[-.005,.005]\times[.1979297,.2079298]^2$. Using derivatives at the actual projected inner products gives $E\ge F+100\sum_i z_i^2$, where $F$ is the true energy after setting all three heights to zero. Interval matrix elimination verifies that the Hessian of $F$ is positive definite on each of five closed subboxes covering the core. The core is convex, so $F$ is strictly convex there. The symmetries $F(u,t,B,C)=F(u,-t,C,B)$ and $F(u,0,B,B)=P(u,\sin B)$ make the isolated two-dimensional root a stationary point at $(a,0,\arcsin b,\arcsin b)$ in all four planar coordinates. It therefore uniquely minimizes $F$, and any full minimizer must also have $z_i=0$. [Core checker](planar.py) · [Root and Hessian checker](certify.py)

Energy diverges at collisions. Compactness of the fivefold product of unit spheres therefore gives attainment of the finite minimum. The proof identifies every configuration attaining that value.

## How the exterior checker computes a box bound

The seven planar inner products are $2u^2-1,\,-u\cos t,\,u\sin(t+B),\,u\sin(C-t),\,-\sin B,\,-\sin C,\,-\cos(B+C)$, with multiplicities $1,2,2,2,1,1,1$. Let $k_i$ and $k_{ij}$ denote the supporting-line slopes for the anchor interactions and the remaining edges. The sum of the planar supporting lines plus $z^\mathsf{T}Hz$ is a lower bound on the full energy, where

$$
H_{ii}=h^2 f''(q_i s_i)
-\frac{2 k_i\max(s_i,0)+\sum_{j\ne i}k_{ij}\max(c_{ij},0)}{1+0.957},
\qquad H_{ij}=k_{ij}/2.
$$

The program bounds diagonal entries from below and encloses the off-diagonal entries. It drops the quadratic contribution when the interval check certifies positive definiteness. Otherwise, it scales by the componentwise upper bounds on $|z_i|$, shifts the matrix and verifies positive principal minors to obtain a correction that may be negative. For the sum of the planar supporting lines, it takes the stronger of a natural interval bound and a centered Taylor bound that preserves cancellations in the linear terms. For $u\sin\theta$ or $u\cos\theta$, angular half-width $\delta$ and radial half-width $\epsilon$ give an absolute remainder at most $u_{\rm mid}\delta^2/2+\epsilon\delta$. An energy exclusion requires strictly positive total slack.

## Reproduction

From this directory, run `python verify.py`. The main certificate uses the Python 3 standard library. To set the worker count, use `python verify.py --workers 2`. The script checks the two-dimensional root, the full seven-dimensional local certificate, the core box and the exterior subdivision. [Recorded output](verification.txt)

To reproduce the numerical search, install NumPy and SciPy and run `python search.py --starts 600 --seed 113005`. The search starts from five freely varying unit vectors. Of 600 starts, 458 reached the neighborhood of the minimizing configuration and 142 reached the neighborhood of the regular triangular bipyramid, with energy about $8.053001152253$. The search uses double precision. The reported global minimum comes from the rigorous enclosure above. [Search record](search.json)

A separately written checker derives the two-pair structure of global minimizers from estimates on 91,359 four-dimensional boxes, then isolates the unique minimum using 6,299 rational rectangles. Its independently computed 50-decimal-place energy interval contains the entire interval from the main certificate. [Independent proof and commands](independent/README.md)

Lean 4.24.0 connects the original ten-term energy to the subdivision checker for exponents 10 and 64 and weight $1/3$. In each box accepted by the exterior energy test, the physical energy strictly exceeds the cutoff. Equality in the core forces all three transverse heights to zero and centers the two angle gaps. The isolated root then fixes the two depths. The formal definition uses rotations of determinant $+1$. The complete compiled-evaluator theorem relies on Lean's compiler for the subdivision computation. The kernel-only replay has its own reproduction instructions. [Lean declarations and reports](../verification/README.md)
