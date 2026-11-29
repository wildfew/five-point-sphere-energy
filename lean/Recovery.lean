import KernelLimit

open Filter Topology Real SphereFive
namespace FiveScale

noncomputable section
variable {p K x y : ℕ → ℝ}

private theorem small_sq {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) :
    ∀ᶠ n in atTop, x n ^ 2 < 1 := by
  have hs : Tendsto (fun n => x n ^ 2) atTop (𝓝 0) := by simpa using hx.pow 2
  exact hs.eventually_lt_const zero_lt_one

theorem trial_valid (hx : Tendsto x atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0)) :
    ∀ᶠ n in atTop, onSphereDistinct (latitudes (x n) (y n)) := by
  filter_upwards [small_sq hx, small_sq hy] with n h₁ h₂
  exact valid _ _ h₁ h₂

private theorem opposed {t : ℕ → ℝ} (q : Kernel) (ht : Tendsto t atTop atTop)
    (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun n => q.cost (t n) (2*x n^2-1)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => 2*x n^2-1) atTop (𝓝 (-1:ℝ)) := by
    simpa using (((tendsto_const_nhds (x := (2:ℝ))).mul (hx.pow 2)).sub
      (tendsto_const_nhds (x := (1:ℝ))))
  exact q.vanish (ht.eventually_ge_atTop 0) (by norm_num : (-1:ℝ)<1) h
    (ht.atTop_mul_neg (by norm_num) h)

theorem trial_energy {t : ℕ → ℝ} {A B C : ℝ} (q : Kernel) (ht : Tendsto t atTop atTop)
    (hx : Tendsto x atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0))
    (hA : Tendsto (fun n => q.cost (t n) (x n)) atTop (𝓝 A))
    (hB : Tendsto (fun n => q.cost (t n) (y n)) atTop (𝓝 B))
    (hC : Tendsto (fun n => q.cost (t n) (x n*y n)) atTop (𝓝 C)) :
    Tendsto (fun n => energy (q.cost (t n)) (latitudes (x n) (y n))) atTop
      (𝓝 (2*A+2*B+4*C)) := by
  have h := ((((hA.const_mul 2).add (hB.const_mul 2)).add (opposed q ht hx)).add
    (opposed q ht hy)).add (hC.const_mul 4)
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [small_sq hx, small_sq hy] with n h₁ h₂
  exact (energy_formula _ _ _ h₁.le h₂.le).symm

/-- Total energy on the ten unordered pairs. The two kernels may be different. -/
def total (q r : Kernel) (p K w : ℝ) (X : Config) : ℝ :=
  energy (q.cost p) X + w * energy (r.cost K) X

theorem critical_recovery (q r : Kernel) {c a b : ℝ} (w : ℝ)
    (hp : Tendsto p atTop atTop) (hc : 0<c)
    (hr : Tendsto (fun n => K n / p n^2) atTop (𝓝 c)) (ha : 0<a) (hb : 0<b) :
    let X := fun n => latitudes (-a/p n) (-b/p n)
    (∀ᶠ n in atTop, onSphereDistinct (X n)) ∧
    Tendsto (fun n => total q r (p n) (K n) w (X n)) atTop
      (𝓝 (4+2*exp (-a)+2*exp (-b)+4*w*exp (c*a*b))) := by
  let x := fun n => -a/p n
  let y := fun n => -b/p n
  have hx : Tendsto x atTop (𝓝 0) := hp.const_div_atTop _
  have hy : Tendsto y atTop (𝓝 0) := hp.const_div_atTop _
  have hxy : Tendsto (fun n => x n*y n) atTop (𝓝 0) := by simpa using hx.mul hy
  have hp₀ := hp.eventually_gt_atTop 0
  have hratio : Tendsto (fun n => K n / p n) atTop atTop := by
    apply (hr.pos_mul_atTop hc hp).congr'
    filter_upwards [hp₀] with n hn
    field_simp [hn.ne']
  have hK : Tendsto K atTop atTop := by
    apply (hratio.atTop_mul_atTop₀ hp).congr'
    filter_upwards [hp₀] with n hn
    field_simp [hn.ne']
  have pole (d : ℝ) : Tendsto (fun n => p n * (-d/p n)) atTop (𝓝 (-d)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hp₀] with n hn
    field_simp [hn.ne']
  have softMixed : Tendsto (fun n => p n * (x n*y n)) atTop (𝓝 0) := by
    apply ((hp.const_div_atTop (a*b))).congr'
    filter_upwards [hp₀] with n hn
    dsimp [x,y]
    field_simp [hn.ne']
  have hardPole (d : ℝ) (hd : 0<d) :
      Tendsto (fun n => K n * (-d / p n)) atTop atBot := by
    apply (hratio.atTop_mul_neg (neg_lt_zero.mpr hd) tendsto_const_nhds).congr
    intro n
    dsimp
    ring
  have hardMixed : Tendsto (fun n => K n * (x n*y n)) atTop (𝓝 (c*a*b)) := by
    apply ((hr.mul_const a).mul_const b).congr
    intro n
    dsimp [x,y]
    simp only [div_eq_mul_inv]
    ring
  refine ⟨trial_valid hx hy, ?_⟩
  have H := trial_energy q hp hx hy
    (q.finite (hp.eventually_ge_atTop 0) hx (pole a))
    (q.finite (hp.eventually_ge_atTop 0) hy (pole b))
    (q.finite (hp.eventually_ge_atTop 0) hxy softMixed)
  have J := trial_energy r hK hx hy
    (r.vanish (hK.eventually_ge_atTop 0) zero_lt_one hx (hardPole a ha))
    (r.vanish (hK.eventually_ge_atTop 0) zero_lt_one hy (hardPole b hb))
    (r.finite (hK.eventually_ge_atTop 0) hxy hardMixed)
  convert H.add (J.const_mul w) using 2
  simp
  ring

#print axioms critical_recovery
end
end FiveScale

