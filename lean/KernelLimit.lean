import SphereFive
import Mathlib.Tactic.FieldSimp

open Filter Topology Real

namespace FiveScale

/-- Gaussian and normalized inverse-power interactions written in correlation coordinates. -/
inductive Kernel where
  | gaussian
  | riesz

noncomputable def Kernel.logProfile (q : Kernel) (g : ℝ) : ℝ :=
  match q with
  | .gaussian => g
  | .riesz => -Real.log (1-g)

noncomputable def Kernel.cost (q : Kernel) (t g : ℝ) := Real.exp (t * q.logProfile g)

theorem riesz_log_bounds {g : ℝ} (h : g < 1) :
    g ≤ -Real.log (1-g) ∧ -Real.log (1-g) ≤ g/(1-g) := by
  have hp : 0 < 1-g := by linarith
  have h₁ := Real.log_le_sub_one_of_pos hp
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h₂
  refine ⟨by linarith, h₂.trans ?_⟩
  exact le_of_eq (by field_simp; ring)

variable {t g : ℕ → ℝ} {v : ℝ}

theorem Kernel.finite (q : Kernel) (ht : ∀ᶠ n in atTop, 0 ≤ t n)
    (hg : Tendsto g atTop (𝓝 0)) (hprod : Tendsto (fun n => t n * g n) atTop (𝓝 v)) :
    Tendsto (fun n => q.cost (t n) (g n)) atTop (𝓝 (Real.exp v)) := by
  apply Real.continuous_exp.continuousAt.tendsto.comp
  cases q with
  | gaussian => exact hprod
  | riesz =>
    have hden : Tendsto (fun n => 1-g n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hg
    have hupper : Tendsto (fun n => t n * g n / (1-g n)) atTop (𝓝 v) := by
      simpa using hprod.div hden one_ne_zero
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hprod hupper
    · filter_upwards [ht, hg.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n hn hgn
      exact mul_le_mul_of_nonneg_left (riesz_log_bounds hgn).1 hn
    · filter_upwards [ht, hg.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n hn hgn
      simpa [Kernel.logProfile, mul_div_assoc] using mul_le_mul_of_nonneg_left (riesz_log_bounds hgn).2 hn

theorem Kernel.vanish (q : Kernel) (ht : ∀ᶠ n in atTop, 0 ≤ t n)
    {l : ℝ} (hl : l < 1) (hg : Tendsto g atTop (𝓝 l))
    (hprod : Tendsto (fun n => t n * g n) atTop atBot) :
    Tendsto (fun n => q.cost (t n) (g n)) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  cases q with
  | gaussian => exact hprod
  | riesz =>
    have hd : 0 < 1-l := by linarith
    have hden := ((tendsto_const_nhds (x := (1:ℝ))).sub hg).inv₀ hd.ne'
    have hupper := hprod.atBot_mul_pos (inv_pos.mpr hd) hden
    apply tendsto_atBot_mono' atTop ?_ hupper
    filter_upwards [ht, hg.eventually_lt_const hl] with n hn hgn
    simpa [Kernel.logProfile, div_eq_mul_inv, mul_assoc] using mul_le_mul_of_nonneg_left (riesz_log_bounds hgn).2 hn

#print axioms Kernel.finite
#print axioms Kernel.vanish
end FiveScale

