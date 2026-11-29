import SquareLimit
import SquareScaling

open Filter Topology Real SphereFive FiveSquare FiveSquareScaling
namespace FiveSquarePatch
noncomputable section

abbrev Patch (X : ℕ → Config) (K x y S z : ℕ → ℝ) (C : ℝ) :=
  Bounds K x y S z (fun n => crossMean (X n)) (fun n => poleA (X n))
    (fun n => poleB (X n)) C

variable {X : ℕ → Config} {p K x y S z : ℕ → ℝ} {C w : ℝ}

private theorem hard_bounded (h : Patch X K x y S z C) (hK : Tendsto K atTop atTop) :
    ∀ᶠ n in atTop, |K n*(x n*y n)| ≤ C+1 := by
  have hE := (matched_hard_product h hK).abs.eventually_lt_const (show |(0:ℝ)|<1 by norm_num)
  filter_upwards [hE,h.mean] with n he hm
  have ht := abs_add_le (K n*crossMean (X n)) (-(K n*crossMean (X n)-K n*(x n*y n)))
  rw [abs_neg,show K n*crossMean (X n)+ -(K n*crossMean (X n)-K n*(x n*y n))
    = K n*(x n*y n) by ring] at ht
  linarith

private theorem mean_negative (h : Patch X K x y S z C) (hC : 0≤C) (hK : Tendsto K atTop atTop) :
    Vanishes (fun n => max (-(K n*crossMean (X n))) 0) := by
  have h₁ := hard_negative_part h hC hK
  have h₂ := matched_hard_product h hK
  apply squeeze_zero' (Eventually.of_forall fun _ => le_max_right ..) _
    (show Tendsto (fun n => max (-(K n*(x n*y n))) 0 +
      |K n*crossMean (X n)-K n*(x n*y n)|) atTop (𝓝 0) by simpa [Vanishes] using h₁.add h₂.abs)
  filter_upwards with n
  apply max_le
  · linarith only [le_max_left (-(K n*(x n*y n))) 0,
      neg_abs_le (K n*crossMean (X n)-K n*(x n*y n))]
  · exact add_nonneg (le_max_right ..) (abs_nonneg _)

private theorem hard_identity {k t X Y : ℝ} (ht : t ≠ 0) :
    k/t^2*((-t*X)*(-t*Y))=k*(X*Y) := by field_simp [ht]

private theorem ratio_small {p K : ℕ → ℝ} (h : Tendsto (fun n => K n/p n) atTop atTop) :
    Vanishes (fun n => p n/K n) := by
  simpa [Vanishes, Function.comp_def] using (tendsto_inv_atTop_zero.comp h)

private theorem signed_height {p K x : ℕ → ℝ} {C : ℝ} (hC : 0≤C)
    (hp : Tendsto p atTop atTop) (hK : Tendsto K atTop atTop)
    (hr : Vanishes (fun n => p n/K n)) (hh : ∀ᶠ n in atTop, K n*x n ≤ 5*C) :
    Vanishes (fun n => max (-(-p n*x n)) 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => le_max_right ..) _
    (show Tendsto (fun n => p n/K n * (5*C)) atTop (𝓝 0) by simpa using hr.mul_const (5*C))
  filter_upwards [hp.eventually_gt_atTop 0,hK.eventually_gt_atTop 0,hh] with n hp' hK' hn
  have hdiv : 0≤p n/K n := div_nonneg hp'.le hK'.le
  apply max_le _ (mul_nonneg hdiv (by positivity))
  have ht := mul_le_mul_of_nonneg_left hn hdiv
  convert ht using 1
  field_simp [hK'.ne']

/-- Exact critical-data bridge, with signed depths -p x and -p y. -/
theorem critical_data (h : Patch X K x y S z C) (hC : 0 ≤ C)
    {c : ℝ} (hc : 0<c) (hp : Tendsto p atTop atTop)
    (hr : Tendsto (fun n => K n/p n^2) atTop (𝓝 c)) :
    CriticalData X p K (fun n => -p n*x n) (fun n => -p n*y n) (fun n => z n/S n) c := by
  have hpt := hp.eventually_gt_atTop 0
  have hR : Tendsto (fun n => K n/p n) atTop atTop := by
    apply (hr.pos_mul_atTop hc hp).congr'
    filter_upwards [hpt] with n hn
    field_simp [hn.ne']
  have hK : Tendsto K atTop atTop := by
    apply (hR.atTop_mul_atTop₀ hp).congr'
    filter_upwards [hpt] with n hn
    field_simp [hn.ne']
  have hkt := hK.eventually_gt_atTop 0
  have hs := ratio_small hR
  have hi : Tendsto (fun n => (K n/p n^2)⁻¹) atTop (𝓝 c⁻¹) := hr.inv₀ hc.ne'
  have hi0 : 0≤c⁻¹ := (inv_pos.mpr hc).le
  have hxn := hard_negative_part h hC hK
  refine ⟨by simpa using h.z1.div h.S1 one_ne_zero,hr,?_,
    signed_height hC hp hK hs h.heightX,signed_height hC hp hK hs h.heightY,?_,
    soft_cross h hs hK,soft_pole_error h.S1 hs hK h.poleU,
    soft_pole_error h.S1 hs hK h.poleV,?_⟩
  · refine ⟨(c⁻¹+1)*(C+1),?_⟩
    filter_upwards [hi.eventually_lt_const (show c⁻¹<c⁻¹+1 by linarith),
      hard_bounded h hK,hpt,hkt] with n hn hh ht hk
    have hid : (-p n*x n)*(-p n*y n) = (K n/p n^2)⁻¹*(K n*(x n*y n)) := by
      field_simp [ht.ne',hk.ne']
    rw [hid,abs_mul,abs_of_nonneg (inv_nonneg.mpr (div_nonneg hk.le (sq_nonneg _)))]
    exact mul_le_mul hn.le hh (abs_nonneg _) (by positivity)
  · apply (show Tendsto (fun n => (K n/p n^2)⁻¹ * max (-(K n*(x n*y n))) 0) atTop (𝓝 0) by
      simpa using hi.mul hxn).congr'
    filter_upwards [hpt,hkt] with n ht hk
    have hpos : 0≤(K n/p n^2)⁻¹ := inv_nonneg.mpr (div_nonneg hk.le (sq_nonneg _))
    rw [mul_max_of_nonneg _ _ hpos,mul_zero]
    congr 1
    field_simp [ht.ne',hk.ne']
  · apply (matched_hard_product h hK).congr'
    filter_upwards [hpt] with n ht
    rw [hard_identity ht.ne']

theorem critical (h : Patch X K x y S z C) (hC : 0≤C) (hw : 0≤w)
    {c v : ℝ} (hc : 0<c) (hp : Tendsto p atTop atTop)
    (hr : Tendsto (fun n => K n/p n^2) atTop (𝓝 c)) (hv : v < FiveScale.criticalValue c w) :
    ∀ᶠ n in atTop, v < FiveScale.total .gaussian .gaussian (p n) (K n) w (X n) :=
  critical_lower hw (critical_data h hC hc hp hr) hv

theorem subcritical (h : Patch X K x y S z C) (hC : 0≤C) (hw : 0≤w) {v : ℝ}
    (hp : Tendsto p atTop atTop) (ho : ∀ᶠ n in atTop, p n≤K n) (hv : v < 4+4*w) :
    ∀ᶠ n in atTop, v < FiveScale.total .gaussian .gaussian (p n) (K n) w (X n) :=
  subcritical_lower hw (hp.eventually_ge_atTop 0) ho
    (mean_negative h hC (tendsto_atTop_mono' atTop ho hp)) hv

theorem supercritical (h : Patch X K x y S z C) (hC : 0≤C) (hw : 0≤w) {v : ℝ}
    (hp : Tendsto p atTop atTop) (ho : ∀ᶠ n in atTop, p n≤K n)
    (hr : Tendsto (fun n => K n/p n^2) atTop atTop) (hv : v < 6+4*w) :
    ∀ᶠ n in atTop, v < FiveScale.total .gaussian .gaussian (p n) (K n) w (X n) := by
  have hK := tendsto_atTop_mono' atTop ho hp
  have hpt := hp.eventually_gt_atTop 0
  have hR : Tendsto (fun n => K n/p n) atTop atTop := by
    apply (hr.atTop_mul_atTop₀ hp).congr'
    filter_upwards [hpt] with n hn
    field_simp [hn.ne']
  have hB : ∃ T : ℝ, ∀ᶠ n in atTop, |K n/p n^2*((-p n*x n)*(-p n*y n))| ≤ T := by
    refine ⟨C+1,?_⟩
    filter_upwards [hard_bounded h hK,hpt] with n hn ht
    rwa [hard_identity ht.ne']
  have hs := ratio_small hR
  exact supercritical_lower hw (hp.eventually_ge_atTop 0) ho hr hB
    (by simpa using h.z1.div h.S1 one_ne_zero) (soft_pole_error h.S1 hs hK h.poleU)
    (soft_pole_error h.S1 hs hK h.poleV) (mean_negative h hC hK) hv

end
end FiveSquarePatch

#print axioms FiveSquarePatch.critical
#print axioms FiveSquarePatch.subcritical
#print axioms FiveSquarePatch.supercritical

