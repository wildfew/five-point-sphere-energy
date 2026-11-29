import GroundBranches
import ShapeBridge
import PhasePhysical

open Filter Topology FiveScale
namespace FiveGlobal
noncomputable section

/-- In the crossover window the infimum is over the entire two-depth quadrant.
Both kernels can be chosen independently. -/
theorem critical (q r : Kernel) {p K : ℕ → ℝ} {w c : ℝ} (hw : 0<w)
    (hp : Tendsto p atTop atTop) (hc : 0<c)
    (hr : Tendsto (fun n => K n/p n^2) atTop (𝓝 c)) :
    Tendsto (fun n => minimumEnergy q r (p n) (K n) w) atTop (𝓝 (criticalValue c w)) :=
  FiveBranches.critical_of_classification FiveShapes.classify q r hw hp hc hr

/-- Lower endpoint, including comparable scales p and K. -/
theorem subcritical (q r : Kernel) {p K : ℕ → ℝ} {w : ℝ} (hw : 0<w)
    (hp : Tendsto p atTop atTop) (ho : ∀ᶠ n in atTop, p n≤K n)
    (hr : Tendsto (fun n => K n/p n^2) atTop (𝓝 0)) :
    Tendsto (fun n => minimumEnergy q r (p n) (K n) w) atTop (𝓝 (4+4*w)) :=
  FiveBranches.subcritical_of_classification FiveShapes.classify q r hw hp ho hr

/-- Upper endpoint, where the slow and hard scales retain six and four contacts. -/
theorem supercritical (q r : Kernel) {p K : ℕ → ℝ} {w : ℝ} (hw : 0<w)
    (hp : Tendsto p atTop atTop) (ho : ∀ᶠ n in atTop, p n≤K n)
    (hr : Tendsto (fun n => K n/p n^2) atTop atTop) :
    Tendsto (fun n => minimumEnergy q r (p n) (K n) w) atTop (𝓝 (6+4*w)) :=
  FiveBranches.supercritical_of_classification FiveShapes.classify q r hw hp ho hr

/-- At equal weights the physical infimum converges to the smaller of the
optimal square energy and ten. -/
theorem equal_weights (q r : Kernel) {p K : ℕ → ℝ} {c : ℝ} (hc : 0<c)
    (hp : Tendsto p atTop atTop) (hr : Tendsto (fun n => K n/p n^2) atTop (𝓝 c)) :
    Tendsto (fun n => minimumEnergy q r (p n) (K n) 1) atTop
      (𝓝 (min (FivePhase.squareGround c) 10)) := by
  rw [← FivePhase.physical_minimum hc]
  exact critical q r zero_lt_one hp hc hr

end
end FiveGlobal

#print axioms FiveGlobal.critical
#print axioms FiveGlobal.subcritical
#print axioms FiveGlobal.supercritical
#print axioms FiveGlobal.equal_weights

