import Recovery

open Filter Topology Real SphereFive
namespace FiveScale
noncomputable section

private theorem sqrttop {p : ℕ → ℝ} (h : Tendsto p atTop atTop) :
    Tendsto (fun n => sqrt (p n)) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [h.eventually_ge_atTop (B^2)] with n hn
  exact (le_abs_self B).trans ((Real.sqrt_sq_eq_abs B) ▸ Real.sqrt_le_sqrt hn)

theorem subcritical_recovery (q r : Kernel) {p K : ℕ → ℝ} (w : ℝ)
    (hp : Tendsto p atTop atTop) (horder : ∀ᶠ n in atTop, p n ≤ K n)
    (hr : Tendsto (fun n => K n / p n^2) atTop (𝓝 0)) :
    ∃ X : ℕ → Config, (∀ᶠ n in atTop, onSphereDistinct (X n)) ∧
      Tendsto (fun n => total q r (p n) (K n) w (X n)) atTop (𝓝 (4+4*w)) := by
  let d := fun n => sqrt (sqrt (K n / p n^2))
  let x := fun n => -1/(p n*d n)
  have hp₀ := hp.eventually_gt_atTop 0
  have hK := tendsto_atTop_mono' atTop horder hp
  have hK₀ := hK.eventually_gt_atTop 0
  have hd₀ : ∀ᶠ n in atTop, 0<d n := by
    filter_upwards [hp₀,hK₀] with n hn hk
    exact Real.sqrt_pos.2 (Real.sqrt_pos.2 (div_pos hk (sq_pos_of_pos hn)))
  have hd : Tendsto d atTop (𝓝 0) := by simpa [d] using hr.sqrt.sqrt
  have hdi : Tendsto (fun n => (d n)⁻¹) atTop atTop :=
    (tendsto_nhdsWithin_iff.mpr ⟨hd,hd₀⟩).inv_tendsto_nhdsGT_zero
  have hsoft : Tendsto (fun n => p n*x n) atTop atBot := by
    apply (tendsto_neg_atTop_atBot.comp hdi).congr'
    filter_upwards [hp₀,hd₀] with n hn dn
    dsimp [x,Function.comp_def]
    field_simp [hn.ne',dn.ne']
  have hxneg : ∀ᶠ n in atTop, x n ≤ 0 := by
    filter_upwards [hp₀, hd₀] with n hn dn
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg hn.le dn.le)
  have hhard : Tendsto (fun n => K n*x n) atTop atBot := by
    apply tendsto_atBot_mono' atTop ?_ hsoft
    filter_upwards [horder,hxneg] with n ho hn
    exact mul_le_mul_of_nonpos_right ho hn
  have hm : Tendsto (fun n => K n*(x n*x n)) atTop (𝓝 0) := by
    apply (show Tendsto (fun n => d n^2) atTop (𝓝 0) by simpa using hd.pow 2).congr'
    filter_upwards [hp₀,hK₀,hd₀] with n pn kn dn
    have hd2 : d n^2 = sqrt (K n/p n^2) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hd4 := Real.sq_sqrt (div_nonneg kn.le (sq_nonneg (p n)))
    have h1 : (d n)^2*(d n)^2 = K n / p n^2 := by rw [hd2, ← sq, hd4]
    dsimp [x]
    field_simp [pn.ne',dn.ne'] at h1 ⊢
    nlinarith only [h1]
  have hm' (t : ℕ → ℝ) (hn : ∀ᶠ n in atTop, 0 ≤ t n) (hk : ∀ᶠ n in atTop, t n ≤ K n) :
      Tendsto (fun n => t n*(x n*x n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
    · filter_upwards [hn] with n ht
      exact mul_nonneg ht (mul_self_nonneg _)
    · filter_upwards [hk] with n ht
      exact mul_le_mul_of_nonneg_right ht (mul_self_nonneg _)
  have hs := hm' p (hp.eventually_ge_atTop 0) horder
  have hxx : Tendsto (fun n => x n*x n) atTop (𝓝 0) := by
    simpa using hm' (fun _ => 1) (Eventually.of_forall (fun _ => zero_le_one))
      (hK.eventually_ge_atTop 1)
  have hx : Tendsto x atTop (𝓝 0) := by
    have h := hxx.sqrt.neg
    simp only [Real.sqrt_zero, neg_zero] at h
    apply h.congr'
    filter_upwards [hxneg] with n hn
    simp [← sq, Real.sqrt_sq_eq_abs, abs_of_nonpos hn]
  refine ⟨fun n => latitudes (x n) (x n), trial_valid hx hx, ?_⟩
  have H := q.vanish (hp.eventually_ge_atTop 0) zero_lt_one hx hsoft
  have J := r.vanish (hK.eventually_ge_atTop 0) zero_lt_one hx hhard
  have A := trial_energy q hp hx hx H H (q.finite (hp.eventually_ge_atTop 0) hxx hs)
  have B := trial_energy r hK hx hx J J (r.finite (hK.eventually_ge_atTop 0) hxx hm)
  convert A.add (B.const_mul w) using 2
  simp
  ring

#print axioms subcritical_recovery

theorem supercritical_recovery (q r : Kernel) {p K : ℕ → ℝ} (w : ℝ)
    (hp : Tendsto p atTop atTop) (horder : ∀ᶠ n in atTop, p n ≤ K n)
    (hr : Tendsto (fun n => K n / p n^2) atTop atTop) :
    ∃ X : ℕ → Config, (∀ᶠ n in atTop, onSphereDistinct (X n)) ∧
      Tendsto (fun n => total q r (p n) (K n) w (X n)) atTop (𝓝 (6+4*w)) := by
  let u := fun n => sqrt (sqrt (p n))
  let x := fun n => -u n / K n
  let y := fun n => -((u n)⁻¹)^2
  have hu : Tendsto u atTop atTop := sqrttop (sqrttop hp)
  have hi : Tendsto (fun n => (u n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hu
  have hK := tendsto_atTop_mono' atTop horder hp
  have hK₀ := hK.eventually_gt_atTop 0
  have u₀ := hu.eventually_gt_atTop 0
  have hp₀ := hp.eventually_gt_atTop 0
  have h4 : ∀ᶠ n in atTop, p n = (u n)^4 := by
    filter_upwards [hp₀] with n pn
    have a : u n^2 = sqrt (p n) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have b := Real.sq_sqrt pn.le
    calc p n = (sqrt (p n))^2 := b.symm
         _ = (u n)^4 := by rw [← a]; ring
  have hsoft : Tendsto (fun n => p n*x n) atTop (𝓝 0) := by
    have h := ((hi.pow 3).mul (tendsto_inv_atTop_zero.comp hr)).neg
    simp only [zero_pow (by decide : (3:ℕ) ≠ 0), zero_mul, neg_zero] at h
    apply h.congr'
    filter_upwards [h4,u₀,hK₀,hp₀] with n hn un kn pn
    dsimp [x,Function.comp_def]
    rw [hn]
    field_simp [un.ne',kn.ne']
  have hx : Tendsto x atTop (𝓝 0) := by
    apply (hsoft.div_atTop hp).congr'
    filter_upwards [hp₀] with n pn
    field_simp [pn.ne']
  have hy : Tendsto y atTop (𝓝 0) := by simpa [y] using (hi.pow 2).neg
  have hxy : Tendsto (fun n => x n*y n) atTop (𝓝 0) := by simpa using hx.mul hy
  have hHardX : Tendsto (fun n => K n*x n) atTop atBot := by
    apply (tendsto_neg_atTop_atBot.comp hu).congr'
    filter_upwards [hK₀] with n kn
    dsimp [x,Function.comp_def]
    field_simp [kn.ne']
  have hSoftY : Tendsto (fun n => p n*y n) atTop atBot := by
    apply (tendsto_neg_atTop_atBot.comp (hu.atTop_mul_atTop₀ hu)).congr'
    filter_upwards [h4,u₀] with n hn un
    dsimp [y,Function.comp_def]
    rw [hn]
    field_simp [un.ne']
  have hHardY : Tendsto (fun n => K n*y n) atTop atBot := by
    apply tendsto_atBot_mono' atTop ?_ hSoftY
    filter_upwards [horder] with n hn
    exact mul_le_mul_of_nonpos_right hn (neg_nonpos.mpr (sq_nonneg _))
  have hMixedK : Tendsto (fun n => K n*(x n*y n)) atTop (𝓝 0) := by
    apply hi.congr'
    filter_upwards [u₀,hK₀] with n un kn
    dsimp [x,y]
    field_simp [un.ne',kn.ne']
  have hMixedP : Tendsto (fun n => p n*(x n*y n)) atTop (𝓝 0) := by
    apply (show Tendsto (fun n => (p n*x n)*y n) atTop (𝓝 0) by simpa using hsoft.mul hy).congr
    intro n
    ring
  refine ⟨fun n => latitudes (x n) (y n), trial_valid hx hy, ?_⟩
  have A := trial_energy q hp hx hy (q.finite (hp.eventually_ge_atTop 0) hx hsoft)
    (q.vanish (hp.eventually_ge_atTop 0) zero_lt_one hy hSoftY)
    (q.finite (hp.eventually_ge_atTop 0) hxy hMixedP)
  have B := trial_energy r hK hx hy
    (r.vanish (hK.eventually_ge_atTop 0) zero_lt_one hx hHardX)
    (r.vanish (hK.eventually_ge_atTop 0) zero_lt_one hy hHardY)
    (r.finite (hK.eventually_ge_atTop 0) hxy hMixedK)
  convert A.add (B.const_mul w) using 2
  simp
  ring

#print axioms supercritical_recovery
end
end FiveScale

