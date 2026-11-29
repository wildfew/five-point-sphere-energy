import PhaseTransition
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
open Filter Topology
namespace FivePhase

def depth (c : ℝ) : ℝ :=
  if h : 0<c then (positive_square_root h).choose else 0

theorem depth_spec {c : ℝ} (hc : 0<c) :
    0<depth c ∧ squareSlope c (depth c)=0 := by
  simpa [depth,dif_pos hc] using (positive_square_root hc).choose_spec

theorem square_value {c : ℝ} (hc : 0<c) :
    squareGround c = energy c (depth c) (depth c) :=
  squareRoot_attains hc (depth_spec hc).1.le (depth_spec hc).2

private theorem slope_increasing {c : ℝ} (hc : 0<c) :
    StrictMonoOn (squareSlope c) (Set.Ici 0) := by
  intro x hx y hy hxy
  have h1 : c*x*x ≤ c*y*y := by
    nlinarith only [mul_nonneg hc.le (mul_nonneg (sub_nonneg.mpr hxy.le)
      (add_nonneg (show 0≤y from hy) (show 0≤x from hx)))]
  have h2 := mul_le_mul (show 2*c*x ≤ 2*c*y by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hxy.le)])
      (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg (by norm_num) hc.le) (show 0≤y from hy))
  unfold squareSlope
  linarith only [h2,Real.exp_lt_exp.mpr (neg_lt_neg hxy)]

private theorem slope_continuous (s : ℝ) : Continuous (fun c => squareSlope c s) := by
  unfold squareSlope
  fun_prop

theorem depth_continuousAt {c : ℝ} (hc : 0<c) : ContinuousAt depth c := by
  have hpos : ∀ᶠ d in 𝓝 c, 0<d := Ioi_mem_nhds hc
  apply tendsto_order.mpr
  constructor
  · intro l hl
    by_cases hl0 : 0 ≤ l
    · have hnegative := slope_increasing hc hl0 (depth_spec hc).1.le hl
      rw [(depth_spec hc).2] at hnegative
      have hev : ∀ᶠ d in 𝓝 c, squareSlope d l<0 :=
        (slope_continuous l).continuousAt.eventually_lt continuousAt_const hnegative
      filter_upwards [hpos,hev] with d hd hf
      by_contra! hn
      have hh := (slope_increasing hd).monotoneOn (depth_spec hd).1.le hl0 hn
      rw [(depth_spec hd).2] at hh
      linarith
    · filter_upwards [hpos] with d hd
      linarith [(depth_spec hd).1]
  · intro l hl
    have hl0 := (depth_spec hc).1.le.trans hl.le
    have hpositive := slope_increasing hc (depth_spec hc).1.le hl0 hl
    rw [(depth_spec hc).2] at hpositive
    have hev : ∀ᶠ d in 𝓝 c, 0<squareSlope d l :=
      continuousAt_const.eventually_lt (slope_continuous l).continuousAt hpositive
    filter_upwards [hpos,hev] with d hd hf
    by_contra! hn
    have hh := (slope_increasing hd).monotoneOn hl0 (depth_spec hd).1.le hn
    rw [(depth_spec hd).2] at hh
    linarith

private theorem exp_difference_lower (c d s : ℝ) :
    (d-c)*s^2*Real.exp (c*s*s) ≤ Real.exp (d*s*s)-Real.exp (c*s*s) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d*s*s-c*s*s)) (Real.exp_pos (c*s*s)).le
  rw [← Real.exp_add,show c*s*s+(d*s*s-c*s*s)=d*s*s by ring] at h
  nlinarith only [h]

private theorem increment_bounds {c d : ℝ} (hc : 0<c) (hd : 0<d) :
    (d-c)*(4*(depth d)^2*Real.exp (c*depth d*depth d)) ≤ squareGround d-squareGround c ∧
    squareGround d-squareGround c ≤ (d-c)*(4*(depth c)^2*Real.exp (d*depth c*depth c)) := by
  constructor
  · have hvalue := squareGround_le c (depth_spec hd).1.le
    rw [square_value hd]
    unfold energy at *
    nlinarith only [hvalue,exp_difference_lower c d (depth d)]
  · have hvalue := squareGround_le d (depth_spec hc).1.le
    rw [square_value hc]
    unfold energy at *
    nlinarith only [hvalue,exp_difference_lower d c (depth c)]

/-- The envelope derivative, proved by squeezing secant slopes between
the parameter derivatives at the two minimizing depths. -/
theorem square_derivative {c : ℝ} (hc : 0<c) :
    HasDerivAt squareGround (4*(depth c)^2*Real.exp (c*depth c*depth c)) c := by
  let L := fun d : ℝ => 4*(depth d)^2*Real.exp (c*depth d*depth d)
  let R := fun d : ℝ => 4*(depth c)^2*Real.exp (d*depth c*depth c)
  let z := 4*(depth c)^2*Real.exp (c*depth c*depth c)
  have hD := depth_continuousAt hc
  have hL : ContinuousAt L c :=
    (continuousAt_const.mul (hD.pow 2)).mul ((continuousAt_const.mul hD).mul hD).rexp
  have hR : ContinuousAt R c := by dsimp [R]; fun_prop
  have hpos : ∀ᶠ d in 𝓝[≠] c, 0<d := nhdsWithin_le_nhds (Ioi_mem_nhds hc)
  have hne : ∀ᶠ d in 𝓝[≠] c, d≠c := self_mem_nhdsWithin
  have bounds : ∀ᶠ d in 𝓝[≠] c, min (L d) (R d) ≤ slope squareGround c d ∧
      slope squareGround c d ≤ max (L d) (R d) := by
    filter_upwards [hpos,hne] with d hd hdc
    obtain ⟨h1,h2⟩ := increment_bounds hc hd
    change (d-c)*L d ≤ _ at h1
    change _ ≤ (d-c)*R d at h2
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hdc with h | h
    · have hz := sub_neg.mpr h
      exact ⟨(min_le_right _ _).trans ((le_div_iff_of_neg hz).mpr (by linarith [mul_comm (R d) (d-c)])),
        ((div_le_iff_of_neg hz).mpr (by linarith [mul_comm (L d) (d-c)])).trans (le_max_left _ _)⟩
    · have hz := sub_pos.mpr h
      exact ⟨(min_le_left _ _).trans ((le_div_iff₀ hz).mpr (by linarith [mul_comm (L d) (d-c)])),
        ((div_le_iff₀ hz).mpr (by linarith [mul_comm (R d) (d-c)])).trans (le_max_right _ _)⟩
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hl : Tendsto L (𝓝[≠] c) (𝓝 z) := hL.continuousWithinAt
  have hr : Tendsto R (𝓝[≠] c) (𝓝 z) := hR.continuousWithinAt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun d => min (L d) (R d))
      (h := fun d => max (L d) (R d)) _ _ (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)
  · simpa [z] using hl.min hr
  · simpa [z] using hl.max hr

/-- One-sided derivatives of the true variational minimum at its unique
crossing. The displayed left derivative is positive, while the right is zero. -/
theorem distinct_one_sided_slopes {c : ℝ} (hc : 0<c) (he : squareGround c=10) :
    let m := 4*(depth c)^2*Real.exp (c*depth c*depth c)
    0<m ∧ HasDerivWithinAt ground m (Set.Iic c) c ∧
      HasDerivWithinAt ground 0 (Set.Ici c) c := by
  have hpos : ∀ᶠ t in 𝓝[Set.Iic c] c, 0<t := nhdsWithin_le_nhds (Ioi_mem_nhds hc)
  have hleft : ground =ᶠ[𝓝[Set.Iic c] c] squareGround := by
    filter_upwards [hpos,self_mem_nhdsWithin] with t ht hl
    have hb := squareGround_strictMono.monotoneOn ht hc hl
    rw [he] at hb
    exact (ground_eq_min_square_ten ht).trans (min_eq_left hb)
  have hright : ground =ᶠ[𝓝[Set.Ici c] c] (fun _ => 10) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0<t := hc.trans_le ht
    have hb := squareGround_strictMono.monotoneOn hc hp ht
    rw [he] at hb
    exact (ground_eq_min_square_ten hp).trans (min_eq_right hb)
  have hD := (depth_spec hc).1
  refine ⟨by positivity, ?_, ?_⟩
  · exact (square_derivative hc).hasDerivWithinAt.congr_of_eventuallyEq_of_mem hleft Set.right_mem_Iic
  · exact (hasDerivAt_const c (10:ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem hright Set.left_mem_Ici

end FivePhase

#print axioms FivePhase.distinct_one_sided_slopes
