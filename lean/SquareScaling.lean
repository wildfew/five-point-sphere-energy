import CompactFive
open Filter Topology Real

namespace FiveSquareScaling
noncomputable section

def Vanishes (f : ℕ → ℝ) := Tendsto f atTop (𝓝 0)

theorem small_of_abs_bound {f g : ℕ → ℝ} (h : ∀ᶠ n in atTop, |f n| ≤ g n)
    (hg : Vanishes g) : Vanishes f := by
  have hm : Tendsto (fun n => -g n) atTop (𝓝 0) := by simpa using hg.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hm hg
    (h.mono (fun _ hn => (abs_le.mp hn).1)) (h.mono (fun _ hn => (abs_le.mp hn).2))

theorem small_times_bounded {f g : ℕ → ℝ} {C : ℝ} (hf : Vanishes f)
    (hg : ∀ᶠ n in atTop, |g n| ≤ C) : Vanishes (fun n => f n*g n) := by
  apply small_of_abs_bound (g := fun n => |f n| * C)
  · filter_upwards [hg] with n hn
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
  · simpa [Vanishes] using hf.abs.mul_const C

/-- Quantitative inequalities from the square patch after multiplying by the hard scale.
Here x,y are signed normal components, S is the transverse Gram determinant,
and z is the pole projected on the (unnormalized) normal. -/
structure Bounds (K x y S z m u v : ℕ → ℝ) (C : ℝ) : Prop where
  x0 : Vanishes x
  y0 : Vanishes y
  S1 : Tendsto S atTop (𝓝 1)
  z1 : Tendsto z atTop (𝓝 1)
  mean : ∀ᶠ n in atTop, |K n*m n| ≤ C
  heightX : ∀ᶠ n in atTop, K n*x n ≤ 5*C
  heightY : ∀ᶠ n in atTop, K n*y n ≤ 5*C
  residual : ∀ᶠ n in atTop, |K n*(S n*m n-x n*y n)| ≤ (4*C^2)/K n
  poleU : ∀ᶠ n in atTop, |K n*(S n*u n-x n*z n)| ≤ 2*C
  poleV : ∀ᶠ n in atTop, |K n*(S n*v n-y n*z n)| ≤ 2*C

variable {p K x y S z m u v : ℕ → ℝ} {C : ℝ}

theorem matched_hard_product (h : Bounds K x y S z m u v C) (hK : Tendsto K atTop atTop) :
    Vanishes (fun n => K n*m n - K n*(x n*y n)) := by
  have h₁ := small_of_abs_bound h.residual (hK.const_div_atTop (4*C^2))
  have h₂ := small_times_bounded (show Vanishes (fun n => 1-S n) by
    simpa [Vanishes] using (tendsto_const_nhds (x := (1:ℝ))).sub h.S1) h.mean
  apply (show Vanishes (fun n => K n*(S n*m n-x n*y n)+(1-S n)*(K n*m n)) by
    simpa [Vanishes] using h₁.add h₂).congr
  intro n
  ring

private theorem negative_product {X Y k d : ℝ} (hk : 0≤k) (hd : 0≤d)
    (hx : k*X≤d) (hy : k*Y≤d) : max (-(k*(X*Y))) 0 ≤ d*(|X|+|Y|) := by
  apply max_le _ (mul_nonneg hd (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  by_cases xp : 0≤X
  · by_cases yp : 0≤Y
    · exact (neg_nonpos.mpr (mul_nonneg hk (mul_nonneg xp yp))).trans
        (mul_nonneg hd (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    · have := mul_le_mul_of_nonneg_right hx (neg_nonneg.mpr (le_of_not_ge yp))
      rw [abs_of_nonneg xp,abs_of_nonpos (le_of_not_ge yp)]
      nlinarith only [this,mul_nonneg hd xp]
  · by_cases yp : 0≤Y
    · have := mul_le_mul_of_nonneg_right hy (neg_nonneg.mpr (le_of_not_ge xp))
      rw [abs_of_nonpos (le_of_not_ge xp),abs_of_nonneg yp]
      nlinarith only [this,mul_nonneg hd yp]
    · exact (neg_nonpos.mpr (mul_nonneg hk
        (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge xp) (le_of_not_ge yp)))).trans
        (mul_nonneg hd (add_nonneg (abs_nonneg _) (abs_nonneg _)))

theorem hard_negative_part (h : Bounds K x y S z m u v C) (hC : 0≤C) (hK : Tendsto K atTop atTop) :
    Vanishes (fun n => max (-(K n*(x n*y n))) 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun _ => le_max_right _ _))
  · filter_upwards [h.heightX, h.heightY,hK.eventually_ge_atTop 0] with n hx hy hk
    exact negative_product hk (by positivity : 0≤5*C) hx hy
  · simpa [Vanishes] using ((h.x0.abs.add h.y0.abs).const_mul (5*C))

theorem soft_cross (h : Bounds K x y S z m u v C)
    (hr : Vanishes (fun n => p n/K n)) (hK : Tendsto K atTop atTop) :
    Vanishes (fun n => p n*m n) := by
  apply (small_times_bounded hr h.mean).congr'
  filter_upwards [hK.eventually_gt_atTop 0] with n hn
  field_simp [hn.ne']

theorem soft_pole_error {q u : ℕ → ℝ}
    (hs : Tendsto S atTop (𝓝 1)) (hr : Vanishes (fun n => p n/K n))
    (hK : Tendsto K atTop atTop) (hu : ∀ᶠ n in atTop, |K n*(S n*u n-q n*z n)| ≤ 2*C) :
    Vanishes (fun n => p n*u n+(-p n*q n)*(z n/S n)) := by
  have h₁ := small_times_bounded hr hu
  have h₂ : Tendsto (fun n => (p n/K n*(K n*(S n*u n-q n*z n)))/S n) atTop (𝓝 0) := by
    simpa using h₁.div hs one_ne_zero
  apply h₂.congr'
  filter_upwards [hK.eventually_gt_atTop 0,hs.eventually_const_lt zero_lt_one] with n hk hn
  field_simp [hk.ne',hn.ne'] <;> ring

#print axioms matched_hard_product
#print axioms hard_negative_part
#print axioms soft_pole_error
end
end FiveSquareScaling

