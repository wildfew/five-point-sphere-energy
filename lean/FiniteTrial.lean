import PhysicalPotential

namespace FiniteTrial

open SphereFive FivePhysical FiveRiesz
noncomputable section

def x : ℝ := 177363598844 / 10000000000000
def y : ℝ := 2015398079454 / 10000000000000
def X : Config := latitudes (-x) (-y)
def previous : Config := latitudes (-(1/50)) (-(1/5))

theorem valid_trial : onSphereDistinct X := by
  apply SphereFive.valid <;> norm_num [x,y]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem bounds :
    mixture (-x) < 9469763528925 / 10000000000000 ∧
    mixture (-y) < 1594503655409 / 10000000000000 ∧
    mixture (x*y) < 14556495411752 / 10000000000000 ∧
    mixture (2*x^2-1) < 9796398773 / 10000000000000 ∧
    mixture (2*y^2-1) < 14783787646 / 10000000000000 := by
  norm_num [x,y,mixture,powerKernel]

/-- The actual sum over ten squared chord distances, at equal-to-one-third
hard weight, is strictly below the exterior subdivision threshold. -/
theorem physical_upper : total V X < 8037909621 / 1000000000 := by
  unfold X
  rw [total_pairs x y (by norm_num [x]) (by norm_num [y])]
  obtain ⟨a,b,c,d,e⟩ := bounds
  unfold pairs
  linarith only [a,b,c,d,e]

theorem previous_enclosure :
    8040675755040388 / 1000000000000000 < total V previous ∧
    total V previous < 8040675755040389 / 1000000000000000 := by
  unfold previous
  rw [total_pairs (1/50) (1/5) (by norm_num) (by norm_num)]
  norm_num [pairs,mixture,powerKernel]

theorem improves_previous : onSphereDistinct X ∧ total V X < total V previous := by
  refine ⟨valid_trial,?_⟩
  linarith only [physical_upper,previous_enclosure.1]

end
end FiniteTrial

#print axioms FiniteTrial.physical_upper
#print axioms FiniteTrial.previous_enclosure
#print axioms FiniteTrial.improves_previous

