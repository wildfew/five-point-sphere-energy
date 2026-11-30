import Attainment
import PhysicalKernel
import FiniteTrial

/-! Attainment for the fixed ten-pair squared-chord potential. -/
namespace FiniteAttainment
open SphereFive FiveScale FivePhysical
noncomputable section

private theorem power_agrees (n : ℕ) {g : ℝ} (hg : g<1) :
    Kernel.riesz.cost (n:ℝ) g = FiveRiesz.powerKernel n (1-g) := by
  rw [riesz_normalization _ _ hg,Real.rpow_neg (by linarith : 0≤1-g), Real.rpow_natCast]
  simp [FiveRiesz.powerKernel]

theorem energy_agrees {X : Config} (hX : onSphereDistinct X) :
    FiveScale.total .riesz .riesz 10 64 (1/3) X = FivePhysical.total V X := by
  rw [total_agrees hX.1]
  have h (g : ℝ) (hg : g ∈ pairProducts X) : FiveRiesz.mixture g =
      Kernel.riesz.cost 10 g + (1/3)*Kernel.riesz.cost 64 g := by
    unfold FiveRiesz.mixture
    rw [← power_agrees 10 (hX.2 g hg), ← power_agrees 64 (hX.2 g hg)]
    norm_num
    <;> ring
  have hn (l : List ℝ) (hl : ∀ g∈l, g∈pairProducts X) :
      (l.map FiveRiesz.mixture).sum =
      (l.map (Kernel.riesz.cost 10)).sum+(1/3)*(l.map (Kernel.riesz.cost 64)).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [h a (hl a (by simp)),ih (fun g hg => hl g (by simp [hg]))]
      ring
  exact (hn _ (fun _ h => h)).symm

/-- The fixed physical problem has an actual minimizer below the strict cutoff
used by the exhaustive geometric certificate. -/
theorem exists_minimum :
    ∃ X : Config, onSphereDistinct X ∧ FivePhysical.total V X < 8037909621/1000000000 ∧
      ∀ Y : Config, onSphereDistinct Y → FivePhysical.total V X ≤ FivePhysical.total V Y := by
  have barrier : 10*(1+(1/3:ℝ)) < (1/3)*Real.exp 64 := by
    linarith only [Real.add_one_le_exp (64:ℝ)]
  obtain ⟨X,hX,h⟩ := FiveAttainment.attained_of_large .riesz .riesz
    (by norm_num : (0:ℝ)≤10) (by norm_num : (0:ℝ)<64) (by norm_num : (0:ℝ)<1/3) barrier
  have best (Y : Config) (hY : onSphereDistinct Y) : FivePhysical.total V X ≤ FivePhysical.total V Y := by
    rw [← energy_agrees hX,← energy_agrees hY,h]
    exact minimum_le _ _ _ _ (by norm_num) hY
  exact ⟨X,hX,(best FiniteTrial.X FiniteTrial.valid_trial).trans_lt FiniteTrial.physical_upper,best⟩

#print axioms exists_minimum
end
end FiniteAttainment
