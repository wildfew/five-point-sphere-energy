# The limiting five-point Gram matrix

Let $x_1,\ldots,x_5$ be unit vectors in $\mathbb R^3$ with $\langle x_i,x_j\rangle\leq0$ for $i\ne j$. Lift them to $(x_i,1)\in\mathbb R^4$. A nonzero linear dependence of the five lifts gives real coefficients satisfying

$$
\sum_i c_i=0,\qquad \sum_i c_i x_i=0.
$$

The sets $P=\{i:c_i>0\}$ and $N=\{i:c_i<0\}$ are nonempty and disjoint. Put $v=\sum_{i\in P}c_i x_i=\sum_{j\in N}(-c_j)x_j$. Taking the scalar product of these two expressions gives

$$
0\leq \|v\|^2=\sum_{i\in P}\sum_{j\in N}c_i(-c_j)\langle x_i,x_j\rangle\leq0.
$$

Thus $v=0$. Each support carries a positive linear dependence, so each has size at least two. Since their total size is at most five, one support has size two. Unit length then forces the two vectors to be antipodal. Every remaining vector is orthogonal to both, since its scalar products with a vector and its negative are both nonpositive.

If the second support also has size two, it gives another antipodal pair. The fifth vector is orthogonal to both pairs. If that support has size three, its normalized coefficients are strictly positive barycentric coordinates of the origin. These three vectors span a plane. A line through the origin contains only two distinct unit vectors, and equal vectors are excluded by the nonpositive off-diagonal bound. This yields the two geometries used for the lower bound over all five-point configurations.

The formal statement provides an actual permutation of the five labels. [Affine classification](../lean/GeometryLimitClassification.lean) · [Passage to the two variational branches](../lean/ShapeBridge.lean)
