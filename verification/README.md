# Reproducing the claims

The energy counts ten unordered pairs. Each number in the [witness Gram matrix](witness.json) is an exact rational number. For a quick independent check run `python code/certificate.py` from the repository root. The verifier recomputes the Gram matrix from the two latitudes, checks the energy table using rational arithmetic, and encloses the phase threshold with rational logarithm bounds. Its expected output is [certificate.json](certificate.json).

## Fixed finite ground state (Theorem 1a)

For the physical potential at weight $1/3$, run `python finite/verify.py` from the root. It checks the isolating box, the seven-dimensional core, and the complete exterior tree with integer interval arithmetic. The [main transcript](../finite/verification.txt) records 148,333 terminal boxes. A second implementation obtains its own 50-decimal-place enclosure. [Independent replay instructions](../finite/independent/README.md) · [Release-run outputs and input hashes](finite-python.json)

The [finite-theorem reproduction guide](finite-lean.md) gives commands for the static library, the compiled-evaluator theorem and the full kernel replay. The following declarations connect the integer computations to the five physical points.

| Declaration | Checked content |
|---|---|
| [FiniteTrial.physical_upper and improves_previous](../lean/FiniteTrial.lean) | An explicit admissible rational-depth trial improves the older witness and falls below the cutoff. |
| [FiniteAttainment.exists_minimum](../lean/FiniteAttainment.lean) | The physical problem attains a minimum below that cutoff. |
| [FiniteGeometry.rootChart_of_energy](../lean/FiniteGeometryCoverage.lean) | Every admissible physical competitor below the cutoff enters the full search domain, including degenerate frame choices. The ten-interaction chart energy agrees with the physical sum. |
| [FiveFiniteLocal.existsUnique_stationary and rootConfig_value](../lean/FiniteLocalRoot.lean) | The isolated root is unique in the displayed box. Its admissible physical energy lies between the stated rational endpoints of width $10^{-59}$. |
| [FiveFiniteLocal.core_minimum](../lean/FiniteLocalBasin.lean) | The ordered root strictly minimizes the two-depth energy on the full depth rectangle induced by the core. |
| [FiniteFlatten.height_gap](../lean/FiniteFlatten.lean) and [FiniteAngles.core_angles](../lean/FiniteAngles.lean) | Projection penalizes all three independent heights, and centering the projected angles forces the two-depth shape at equality. |
| [FiniteCore.physical_core](../lean/FiniteCore.lean) and [FiniteCore.rotation_of_gram](../lean/FiniteRotation.lean) | Every physical configuration in the core satisfies the energy bound. Equality fixes its Gram orbit, and the explicit representative has a single orbit under determinant-one rotations and relabeling. |
| [FiniteCover.physical_exterior](../lean/FiniteCoverPhysical.lean) | For an actual configuration in a box accepted by the exterior predicate, the original ten-pair energy is strictly greater than $8.037909621$. This includes the outward rounding, the seven interaction terms and the quadratic bound for three independent heights. |
| [FiveFiniteGlobal.classification_of_tree](../lean/FiniteGlobal.lean) | The full subdivision certificate implies the global bound and its equality case for all five distinct points on the unit sphere. The only data argument is the coverage proof for the specified root box. |

The closed compiled-evaluator theorem is [FiveFiniteNative.classification](../finite/native/FiniteGlobalNative.lean). Its only hypothesis on the input is that the five unit vectors are distinct. For the single Boolean assertion covering the subdivision, Lean 4.24.0 reports `Lean.ofReduceBool` and `Lean.trustCompiler`. The real-variable proof, the equality case and the rational enclosure use the standard kernel axioms. [Complete compiled-evaluator transcript](finite-native.json) · [Compiler trust documented by Lean](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)

The full kernel-only check of `FiveFiniteGlobal.classification` remains to be done. The ordinary compiled-evaluator theorem and the two integer-checker runs cover the full subdivision or search domain. [Kernel-only replay guide](finite-kernel.md)

## Main declarations checked by Lean

| Lean file | Declaration | Scope |
|---|---|---|
| [WeightInterval.lean](../lean/WeightInterval.lean) | `FiveWeightInterval.physicalInterval` | The fixed five distinct points, ten physical squared distances, strict complete monotonicity at every order, every weight in the closed interval [3/10, 2/5], and a uniform strict gap above 3/1000 against the triangular bipyramid and every square-pyramid height. Rotations, relabelings, and the additional antipodal and oblique-square reductions are explained in the paper. |
| [GlobalFive.lean](../lean/GlobalFive.lean) | `FiveGlobal.critical, FiveGlobal.subcritical, FiveGlobal.supercritical` | End-to-end convergence of the infimum over every distinct five-point configuration in all three regimes, independently for both kernels and all fixed positive weights. FiveGlobal.equal_weights links the physical infimum to the equal-weight square branch and the value ten. |
| [PhasePhysical.lean](../lean/PhasePhysical.lean) | `FivePhase.physical_first_order_transition, FivePhase.physical_finite_attainment` | The actual equal-weight critical value has a unique crossing in the stated rational interval. Its left derivative is strictly positive and its right derivative is zero. The companion theorem identifies when finite optimal depths exist. |
| [Attainment.lean](../lean/Attainment.lean) | `FiveAttainment.eventually_attained` | For eventually nonnegative slow scale and hard scale tending to infinity, a distinct five-point configuration eventually attains the infimum. The three infimum limits therefore give the limits of actual minima. |
| [PhysicalPotential.lean](../lean/PhysicalPotential.lean) | `FivePhysical.five_point_conjecture_fails` | Self-contained main counterexample at one third. The exponent pair is (10,64). |
| [GroundUpper.lean](../lean/GroundUpper.lean) | `FiveScale.critical_upper and both endpoint upper theorems` | Bounds for the unrestricted infimum over all configurations throughout all three scaling regimes, including zero limiting depths in the critical variational infimum. The two kernels are independently Gaussian or normalized Riesz. |
| [KernelLimit.lean](../lean/KernelLimit.lean) | `FiveScale.Kernel.finite, FiveScale.Kernel.vanish` | Finite scaled correlations give the exponential response. Diverging negative scaled correlations give zero, under the displayed hypotheses on the correlation. |
| [PhysicalKernel.lean](../lean/PhysicalKernel.lean) | `FiveScale.riesz_normalization` | The logarithmic Riesz representation equals the real inverse power on every admissible correlation. The analogous theorem gives the squared-distance Gaussian normalization. |
| [Recovery.lean](../lean/Recovery.lean) | `FiveScale.critical_recovery` | Explicit, eventually admissible five-point configurations recover the energy of any strictly positive pair of limiting depths. |
| [EndpointRecovery.lean](../lean/EndpointRecovery.lean) | `FiveScale.subcritical_recovery, FiveScale.supercritical_recovery` | Actual five-point recovery sequences attain 4+4w and 6+4w at the two ends. |
| [PhaseMinimum.lean](../lean/PhaseMinimum.lean) | `FivePhase.ground_eq_min_square_ten` | For every c>0, the infimum of the two-depth equal-weight objective is exactly the smaller of the square-branch infimum and 10, over the full nonnegative quadrant. |
| [PhaseTransition.lean](../lean/PhaseTransition.lean) | `FivePhase.unique_phase_transition` | The unique positive crossing separates those two branches for all positive parameters. |
| [PhaseSlope.lean](../lean/PhaseSlope.lean) | `FivePhase.distinct_one_sided_slopes` | The scalar optimum has a positive left derivative and zero right derivative at the crossing. |
| [PhaseBracket.lean](../lean/PhaseBracket.lean) | `FivePhase.certified_crossing_bounds` | Rational enclosures for the transcendental root and for 0.12773629 < c* < 0.12773632. |
| [CompactFive.lean](../lean/CompactFive.lean) | `FiveScale.compact_gram` | Bounded-energy configurations have a subsequence whose fifteen coordinates converge and whose limiting Gram matrix is normalized with nonpositive off-diagonal entries. |
| [ShapeBridge.lean](../lean/ShapeBridge.lean) | `FiveShapes.classify` | Every limiting unit Gram array with nonpositive off-diagonal entries admits one of the two labeled normal forms, with an explicit permutation. |
| [GeometryLimitClassification.lean](../lean/GeometryLimitClassification.lean) | `GeometryLimitClassification.classify` | The positive and negative supports of an affine dependence produce either two antipodal pairs or an antipodal pair and a positive balanced triple. |
| [TriangleFrame.lean](../lean/TriangleFrame.lean) | `FiveTriangleFrame.triangleCritical, FiveTriangleFrame.triangleSubcritical` | The six true cross interactions in the triangular case give a strict gap. The proof constructs the moving triangle foot and its positive weights from the coordinates. The comparable-scale case includes p=K. |
| [SquareFrame.lean](../lean/SquareFrame.lean) | `FiveSquareFrame.square_bounds` | Actual convergence to the oriented square and a uniform bound on correlations give the quantitative patch estimates. |
| [SquarePatchLower.lean](../lean/SquarePatchLower.lean) | `FiveSquarePatch.critical, FiveSquarePatch.subcritical, FiveSquarePatch.supercritical` | The three matching lower bounds in the square case. The critical estimate includes escaping or oscillating depths. |
| [GroundLimit.lean](../lean/GroundLimit.lean) | `FiveGround.extraction_of_two_branches` | Passage from the subsequence estimates in the two geometric cases to the lower bound over all configurations, together with the matching recovery upper bounds. |

The [static-library kernel transcript](lean.json) contains the source hash and exit code for every module, the compiler version and the pinned mathlib commit. The supporting files include the coordinate model, auxiliary energy inequalities, and a second explicit counterexample at exponents 20 and 1,000,000. The [runner](../code/verify_lean.py) compiles fresh local modules in dependency order and rejects proof placeholders, local axiom declarations, and audited theorem dependencies outside the three standard axioms. Its portable command paths use `<clean-build>` for the temporary directory. The standard kernel axioms reported in this release are propositional extensionality, classical choice, and quotient soundness.

## Reading the asymptotic claims

The full lower bound starts with an arbitrary bounded-energy sequence of five points. Compactness and the [affine classification](gram-classification.md) supply a labeled limiting geometry. The triangle and square estimates control both possibilities, including noncompact depth parameters in the critical square case. Recovery gives the opposite bound. The top-level theorems require only the physical scale and weight hypotheses. The phase transition concerns the limiting curve as a function of the scale ratio. [All three physical limits](../lean/GlobalFive.lean) · [Transition and slopes](../lean/PhasePhysical.lean)

The additional exclusions for arbitrary antipodal pairs and tilted squares, the unequal-weight off-diagonal example and phase portrait, the polynomial kernel, the continuum of soft exponents, and finer shape statements in the appendices are presented as written arguments. The separate exact Python checker verifies the numerical inequalities used in the unequal-weight example. The figure uses 240 parameter values and eight tighter spot checks. [Figure reproduction record](figure.json) · [Extended arguments](../TWO-SCALE.md)

The manuscript has not been independently refereed. The research log gives the original conjecture and the closest prior results. [Research and priority record](../RESEARCH_LOG.md)
