import PhysicalPotential

namespace FiveWeightInterval

open SphereFive FiveRiesz
noncomputable section

/-- The interaction is a function of the actual squared chordal distance. -/
def potential (w s : ℝ) : ℝ := (2/s)^10 + w*(2/s)^64

def kernel (w t : ℝ) : ℝ := powerKernel 10 (1-t) + w*powerKernel 64 (1-t)

def component (n : ℕ) (x y : ℝ) : ℝ :=
  2*powerKernel n (1+x) + 2*powerKernel n (1+y) +
  4*powerKernel n (1-x*y) + powerKernel n (1-(2*x^2-1)) + powerKernel n (1-(2*y^2-1))

def value (w x y : ℝ) : ℝ := component 10 x y + w*component 64 x y

theorem signedDerivatives {w : ℝ} (hw : 0 < w) (n : ℕ) (s : ℝ) (hs : 0 < s) :
    0 < (-1:ℝ)^n * iteratedDeriv n (potential w) s := by
  have hf : potential w = FivePointSmoothness.inversePowerPair 10 64 (2^10) (w*2^64) := by
    funext t
    simp only [potential, FivePointSmoothness.inversePowerPair, zpow_neg, zpow_natCast,
      div_eq_mul_inv]
    ring
  rw [hf]
  exact FivePointSmoothness.all_orders 10 64 (by decide) (by decide) _ _
    (by norm_num) (mul_pos hw (by norm_num)) n s hs

theorem kernelIdentity (w t : ℝ) : potential w (2*(1-t)) = kernel w t := by
  have h : (2:ℝ)/(2*(1-t)) = 1/(1-t) := by
    by_cases hz : 1-t=0
    · simp [hz]
    · field_simp
  simp only [potential,h,kernel,powerKernel,div_pow,one_pow]

theorem totalValue (w x y : ℝ) (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) :
    FivePhysical.total (potential w) (latitudes (-x) (-y)) = value w x y := by
  have hnx : (-x)^2 ≤ 1 := by simpa using hx
  have hny : (-y)^2 ≤ 1 := by simpa using hy
  have hc := norms _ _ hnx hny
  have agrees (c : Config) (hn : squaredNorms c = [1,1,1,1,1]) :
      FivePhysical.total (potential w) c = energy (kernel w) c := by
    simp [squaredNorms] at hn
    rcases hn with ⟨ha,hb,hd,he,hf⟩
    simp [FivePhysical.total,FivePhysical.distances,energy,pairProducts,FivePhysical.chord,
      ha,hb,hd,he,hf,kernelIdentity]
  rw [agrees _ hc, energy_formula _ _ _ hnx hny]
  simp only [value,component,kernel,neg_sq,neg_mul_neg,sub_neg_eq_add]
  ring

theorem componentSquare (n : ℕ) (r : ℝ) : component n r r = squarePart n r := by
  dsimp [component,squarePart,oppWeight,powerKernel]
  rw [show 1-(2*r^2-1) = 2*(1-r^2) by ring, show r*r = r^2 by ring]
  simp only [mul_pow,mul_inv_rev,div_eq_mul_inv]
  ring

private def q (w r : ℝ) := support 10 (1/15) r + w*support 64 (1/15) r
private def a (w : ℝ) := (q w 1 + q w (-1) - 2*q w 0)/2
private def b (w : ℝ) := (q w 1 - q w (-1))/2
private def c (w : ℝ) := q w 0 - value w (1/50) (1/5) - 3/1000

private theorem endpointSquare (w : ℝ) (hw : 0 ≤ w) (ha : 0 < a w)
    (hd : (b w)^2 < 4*a w*c w) {r : ℝ} (hlo : -1 < r) (hhi : r < 1) :
    value w (1/50) (1/5) + 3/1000 < value w r r := by
  have hid : q w r - value w (1/50) (1/5) - 3/1000 = a w*r^2+b w*r+c w := by
    dsimp [q,a,b,c,support,powerKernel,oppWeight]
    ring
  have hpos : 0 < a w*r^2+b w*r+c w := by
    have h : 0 < (4*a w)*(a w*r^2+b w*r+c w) := by
      nlinarith only [sq_nonneg (2*a w*r+b w),hd]
    exact pos_of_mul_pos_right h (by linarith only [ha])
  have hq : q w r ≤ value w r r := by
    rw [value,componentSquare,componentSquare,q]
    exact add_le_add (supportLower 10 hlo hhi)
      (mul_le_mul_of_nonneg_left (supportLower 64 hlo hhi) hw)
  linarith only [hpos,hid,hq]

private theorem lowSquare {r : ℝ} (hlo : -1 < r) (hhi : r < 1) :
    value (3/10) (1/50) (1/5) + 3/1000 < value (3/10) r r := by
  apply endpointSquare _ (by norm_num) _ _ hlo hhi <;>
    norm_num [a,b,c,q,value,component,support,powerKernel,oppWeight]

private theorem highSquare {r : ℝ} (hlo : -1 < r) (hhi : r < 1) :
    value (2/5) (1/50) (1/5) + 3/1000 < value (2/5) r r := by
  apply endpointSquare _ (by norm_num) _ _ hlo hhi <;>
    norm_num [a,b,c,q,value,component,support,powerKernel,oppWeight]

private theorem affineGap {A B C D w : ℝ} (hlo : 3/10 ≤ w) (hhi : w ≤ 2/5)
    (hl : A+(3/10)*B+3/1000 < C+(3/10)*D)
    (hh : A+(2/5)*B+3/1000 < C+(2/5)*D) :
    A+w*B+3/1000 < C+w*D := by
  by_cases hd : 0 ≤ D-B
  · nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hlo) hd]
  · have hdiff : 0 ≤ B-D := by linarith only [lt_of_not_ge hd]
    nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hhi) hdiff]

/-- One explicit configuration and a uniform strict energy gap throughout the closed
weight interval, for unsigned squared chordal distances in the actual coordinates. -/
theorem physicalInterval :
    ∃ C : Config, C = latitudes (-(1/50)) (-(1/5)) ∧ onSphereDistinct C ∧
    ∀ w : ℝ, 3/10 ≤ w → w ≤ 2/5 →
      (∀ n : ℕ, ∀ s : ℝ, 0 < s → 0 < (-1:ℝ)^n * iteratedDeriv n (potential w) s) ∧
      FivePhysical.total (potential w) C + 3/1000 <
        FivePhysical.total (potential w) (latitudes (-(0:ℝ)) (-(1/2))) ∧
      ∀ r : ℝ, -1 < r → r < 1 → FivePhysical.total (potential w) C + 3/1000 <
        FivePhysical.total (potential w) (latitudes (-r) (-r)) := by
  refine ⟨_, rfl, valid _ _ (by norm_num) (by norm_num), ?_⟩
  intro w hlo hhi
  refine ⟨signedDerivatives (by linarith only [hlo]), ?_, ?_⟩
  · rw [totalValue _ _ _ (by norm_num) (by norm_num),
        totalValue _ _ _ (by norm_num) (by norm_num)]
    apply affineGap hlo hhi <;> norm_num [component,powerKernel]
  · intro r hr hr'
    have hrsq : r^2 ≤ 1 := by nlinarith [mul_nonneg (le_of_lt (sub_pos.mpr hr')) (le_of_lt (sub_pos.mpr hr))]
    rw [totalValue _ _ _ (by norm_num) (by norm_num),totalValue _ r r hrsq hrsq]
    exact affineGap hlo hhi (lowSquare hr hr') (highSquare hr hr')

#print axioms physicalInterval

end
end FiveWeightInterval
