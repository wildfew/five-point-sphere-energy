import PhaseMinimum
import PhaseRoot
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace FivePhase

def squareSlope (c s : ℝ) : ℝ :=
  2*c*s*Real.exp (c*s*s)-Real.exp (-s)

private theorem tangent_exp (x y : ℝ) :
    Real.exp x*(1+(y-x)) ≤ Real.exp y := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,show x+(y-x)=y by ring] at h
  linarith

/-- At a zero of the square first-order equation the whole objective has
an explicit positive quadratic lower support in the depth variable. -/
theorem square_support {c s : ℝ} (hs : squareSlope c s=0) (t : ℝ) :
    energy c s s + 4*c*Real.exp (c*s*s)*(t-s)^2 ≤ energy c t t := by
  have h1 := tangent_exp (-s) (-t)
  have h2 := tangent_exp (c*s*s) (c*t*t)
  unfold squareSlope at hs
  unfold energy
  nlinarith only [h1,h2,congrArg (fun z:ℝ => z*(t-s)) hs]

theorem squareRoot_attains {c s : ℝ} (hc : 0<c) (hs : 0≤s)
    (he : squareSlope c s=0) :
    squareGround c = energy c s s := by
  apply le_antisymm (squareGround_le c hs)
  apply le_csInf (show (squares c).Nonempty from ⟨_,0,le_rfl,rfl⟩)
  rintro t ⟨b,hb,rfl⟩
  have h := square_support he b
  nlinarith only [h, mul_nonneg (mul_nonneg hc.le (Real.exp_pos (c*s*s)).le) (sq_nonneg (b-s))]

theorem positive_square_root {c : ℝ} (hc : 0<c) :
    ∃ s>0, squareSlope c s=0 := by
  let M := 1+1/(2*c)
  have hM : 0<M := by dsimp [M]; positivity
  have hzero : squareSlope c 0 < 0 := by simp [squareSlope]
  have hpos : 0 < squareSlope c M := by
    have hmul : 2*c*M = 2*c+1 := by
      dsimp [M]
      field_simp
    have hor := Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg hc.le hM.le) hM.le)
    have hneg := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hM.le)
    unfold squareSlope
    rw [hmul]
    nlinarith only [hor,hneg,hc,mul_nonneg hc.le (sub_nonneg.mpr hor)]
  have hcont : Continuous (squareSlope c) := by unfold squareSlope; fun_prop
  obtain ⟨s,hI,he⟩ := intermediate_value_Icc hM.le hcont.continuousOn
      (show 0 ∈ Set.Icc _ _ from ⟨hzero.le,hpos.le⟩)
  exact ⟨s,lt_of_le_of_ne hI.1 (by intro h; rw [← h] at he; linarith),he⟩

theorem squareGround_strictMono : StrictMonoOn squareGround (Set.Ioi (0:ℝ)) := by
  intro c hc d hd hcd
  obtain ⟨s,hs,he⟩ := positive_square_root hd
  rw [squareRoot_attains hd hs.le he]
  apply lt_of_le_of_lt (squareGround_le c hs.le)
  unfold energy
  have harg := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hcd hs) hs)
  linarith

/-- Witnesses for the crossing parameter, its finite optimal depth and the
value q in the manuscript's transcendental equation. -/
theorem crossing_from_root {q : ℝ} (hq : 0<q) (hq' : q<1/2) (he : rootEquation q=0) :
    let s := -Real.log q
    let c := q/(2*s*(3/2-q))
    0<c ∧ 0<s ∧ squareSlope c s=0 ∧ squareGround c=10 := by
  let v := 3/2-q
  let s := -Real.log q
  let c := q/(2*s*v)
  have hv : 0<v := by dsimp [v]; linarith
  have hs : 0<s := neg_pos.mpr (Real.log_neg hq (by linarith))
  have hc : 0<c := div_pos hq (mul_pos (mul_pos (by norm_num) hs) hv)
  have hrel : 2*v*Real.log v = q*s := by
    dsimp [v,s]
    unfold rootEquation at he
    linarith
  have hcden : c*(2*s*v)=q := by dsimp [c]; field_simp
  have hx : c*s*s=Real.log v := by
    apply (mul_left_cancel₀ (show 2*v≠0 by positivity))
    nlinarith only [hrel,congrArg (fun z:ℝ => z*s) hcden]
  have hposExp : Real.exp (c*s*s) = v := by rw [hx,Real.exp_log hv]
  have hnegExp : Real.exp (-s) = q := by dsimp [s]; rw [neg_neg, Real.exp_log hq]
  have hzero : squareSlope c s=0 := by
    unfold squareSlope
    rw [hposExp,hnegExp]
    nlinarith only [hcden]
  change 0<c ∧ 0<s ∧ squareSlope c s=0 ∧ squareGround c=10
  refine ⟨hc,hs,hzero,?_⟩
  rw [squareRoot_attains hc hs.le hzero]
  unfold energy
  rw [hposExp,hnegExp]
  dsimp [v]
  ring

/-- A unique positive crossing separates the two open branches.
The quantification is over the unrestricted limiting variational problem. -/
theorem unique_phase_transition :
    ∃! c : ℝ, 0<c ∧ squareGround c=10 ∧
      (∀ t, 0<t → t<c → ground t = squareGround t ∧ ground t<10) ∧
      (∀ t, c<t → ground t=10 ∧ 10<squareGround t) := by
  obtain ⟨q,hq,_⟩ := root_existsUnique
  let c := q/(2*(-Real.log q)*(3/2-q))
  obtain ⟨hc,_,_,hcross⟩ := crossing_from_root hq.1.1 hq.1.2 hq.2
  change 0<c at hc
  change squareGround c=10 at hcross
  refine ⟨c,⟨hc,hcross,?_,?_⟩,?_⟩
  · intro t ht htc
    have hlt := squareGround_strictMono ht hc htc
    rw [hcross] at hlt
    rw [ground_eq_min_square_ten ht,min_eq_left hlt.le]
    exact ⟨rfl,hlt⟩
  · intro t hct
    have ht := hc.trans hct
    have hlt := squareGround_strictMono hc ht hct
    rw [hcross] at hlt
    rw [ground_eq_min_square_ten ht,min_eq_right hlt.le]
    exact ⟨rfl,hlt⟩
  · intro t ht
    exact squareGround_strictMono.injOn ht.1 hc (ht.2.1.trans hcross.symm)

end FivePhase

#print axioms FivePhase.unique_phase_transition
