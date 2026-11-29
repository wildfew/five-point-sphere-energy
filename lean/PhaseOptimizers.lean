import PhaseSlope

noncomputable section
namespace FivePhase

private theorem ground_le_value {c a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    ground c ≤ energy c a b := by
  apply csInf_le _ (show energy c a b ∈ values c from ⟨a,ha,b,hb,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨x,_,y,_,rfl⟩
  unfold energy
  linarith only [Real.exp_pos (-x),Real.exp_pos (-y),Real.exp_pos (c*x*y)]

/-- Exactly the square-depth pair can attain the global infimum at
finite depths, and it does so precisely up to and including the crossing. -/
theorem finite_attainment_iff {c a b : ℝ} (hc : 0<c) (ha : 0≤a) (hb : 0≤b) :
    energy c a b = ground c ↔ squareGround c ≤ 10 ∧ a=depth c ∧ b=depth c := by
  constructor
  · intro he
    have ht := he.le.trans (ground_le_ten c)
    have hposA : 0<a := lt_of_le_of_ne ha (by
      intro h
      rw [← h] at ht
      simp [energy] at ht
      linarith only [ht,Real.exp_pos (-b)])
    have hposB : 0<b := lt_of_le_of_ne hb (by
      intro h
      rw [← h] at ht
      simp [energy] at ht
      linarith only [ht,Real.exp_pos (-a)])
    have hab := diagonal_of_low_minimum hc hposA hposB ht (fun x hx y hy =>
      he.le.trans (ground_le_value hx hy))
    subst b
    have hlo := squareGround_le c ha
    have hsame : energy c a a = squareGround c :=
      le_antisymm (he.le.trans (ground_le_square c)) hlo
    have hroot := (depth_spec hc).2
    have hs := square_support hroot a
    rw [← square_value hc,hsame] at hs
    have hp : 0<4*c*Real.exp (c*depth c*depth c) := by positivity
    have hd : a = depth c := by
      by_contra h
      linarith only [hs, mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr h))]
    exact ⟨hlo.trans ht,hd,hd⟩
  · rintro ⟨hval,rfl,rfl⟩
    rw [ground_eq_min_square_ten hc,min_eq_left hval,square_value hc]

end FivePhase

#print axioms FivePhase.finite_attainment_iff
