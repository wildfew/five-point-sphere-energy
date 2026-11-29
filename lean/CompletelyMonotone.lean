import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FivePointSmoothness

noncomputable section

def amplitude (p : ℕ) (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n+1 => amplitude p a n * ((p:ℝ)+n)

def D (p : ℕ) (a : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ((-1:ℝ)^n * amplitude p a n) * s ^ (-((p:ℤ)+n))

private theorem amp_pos (p : ℕ) (hp : 0<p) (a : ℝ) (ha : 0<a) (n : ℕ) :
    0 < amplitude p a n := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    exact mul_pos ih (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hp) (Nat.cast_nonneg n))

private theorem sign_pos (p : ℕ) (hp : 0<p) (a : ℝ) (ha : 0<a) (n : ℕ) (s : ℝ) (hs : 0<s) :
    0 < (-1:ℝ)^n * D p a n s := by
  unfold D
  rw [← mul_assoc, ← mul_assoc, ← mul_pow]
  norm_num
  exact mul_pos (amp_pos p hp a ha n) (zpow_pos hs _)

private theorem derivative_step (p : ℕ) (a : ℝ) (n : ℕ) (s : ℝ) (hs : 0<s) :
    HasDerivAt (D p a n) (D p a (n+1) s) s := by
  have h := (hasDerivAt_zpow (-((p:ℤ)+n)) s (Or.inl hs.ne')).const_mul
    ((-1:ℝ)^n * amplitude p a n)
  unfold D
  convert h using 1
  simp only [amplitude, Nat.cast_succ, pow_succ, Int.cast_neg, Int.cast_add, Int.cast_natCast]
  rw [show -((p:ℤ)+(n+1)) = -((p:ℤ)+n)-1 by ring]
  ring

def inversePowerPair (p q : ℕ) (a b s : ℝ) : ℝ :=
  a * s ^ (-(p:ℤ)) + b * s ^ (-(q:ℤ))

private theorem derivative_formula (p q : ℕ) (a b : ℝ) (n : ℕ) :
    ∀ s>0, iteratedDeriv n (inversePowerPair p q a b) s = D p a n s + D q b n s := by
  induction n with
  | zero =>
    intro s _
    simp [D, amplitude, inversePowerPair]
  | succ n ih =>
    intro s hs
    have hd := (derivative_step p a n s hs).add (derivative_step q b n s hs)
    have heq : iteratedDeriv n (inversePowerPair p q a b) =ᶠ[nhds s]
        (fun t => D p a n t + D q b n t) :=
      (lt_mem_nhds hs).mono fun t ht => ih t ht
    rw [iteratedDeriv_succ]
    exact (hd.congr_of_eventuallyEq heq).deriv

/-- Every positive sum of two inverse-power repulsions has strictly signed derivatives. -/
theorem all_orders (p q : ℕ) (hp : 0<p) (hq : 0<q) (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (n : ℕ) (s : ℝ) (hs : 0<s) :
    0 < (-1:ℝ)^n * iteratedDeriv n (inversePowerPair p q a b) s := by
  rw [derivative_formula p q a b n s hs, mul_add]
  exact add_pos (sign_pos p hp a ha n s hs) (sign_pos q hq b hb n s hs)

theorem normalized_pair (p q : ℕ) (hp : 0<p) (hq : 0<q) (n : ℕ) (s : ℝ) (hs : 0<s) :
    0 < (-1:ℝ)^n * iteratedDeriv n (fun t : ℝ => (2/t)^p + (2/t)^q) s := by
  have hform : (fun t : ℝ => (2/t)^p + (2/t)^q) = inversePowerPair p q (2^p) (2^q) := by
    ext t
    simp [inversePowerPair, div_eq_mul_inv, mul_pow, zpow_neg]
  rw [hform]
  exact all_orders p q hp hq _ _ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _) n s hs

#print axioms normalized_pair

end
end FivePointSmoothness
