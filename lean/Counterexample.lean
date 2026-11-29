import Five
import SphereFive

namespace FiveCounterexample

open FivePoint SphereFive

theorem geometric_counterexample :
    ∃ C : Config, onSphereDistinct C ∧
      energy law C < energy law (latitudes 0 (-(1/2))) ∧
      ∀ z : ℝ, -1 < z → z < 1 → energy law C < energy law (latitudes z z) := by
  have hx : x^2 < 1 := by norm_num [x]
  have hy : y^2 < 1 := by norm_num [y]
  refine ⟨latitudes x y, valid _ _ hx hy, ?_, ?_⟩
  · rw [energy_formula law _ _ hx.le hy.le, bipyramid]
    exact witness_bound.trans ((by norm_num : (117:ℝ)/10 < 12).trans bipyramid_bound)
  · intro z hlo hhi
    have hz : z^2 ≤ 1 := by nlinarith [mul_nonneg (le_of_lt (sub_pos.mpr hhi)) (le_of_lt (sub_pos.mpr hlo))]
    rw [energy_formula law _ _ hx.le hy.le, square law z hz]
    exact (simultaneous_exclusion z hlo hhi).1

#print axioms geometric_counterexample

end FiveCounterexample
