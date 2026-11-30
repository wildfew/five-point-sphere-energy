import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FiniteGeometryTrig
open Filter Topology Real
noncomputable section

def term (x : ℝ) (e k : ℕ) := (-1:ℝ)^k*x^(2*k+e)/(Nat.factorial (2*k+e):ℝ)

theorem advance (x : ℝ) (e k : ℕ) :
    term x e (k+1) =
    (term x e k * (-(x*x))) / (((2*k+e+1:ℕ):ℝ)*((2*k+e+2:ℕ):ℝ)) := by
  unfold term
  rw [show 2*(k+1)+e=2*k+e+2 by omega,pow_add,Nat.factorial_succ,Nat.factorial_succ,pow_succ (-1:ℝ)]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private theorem shrink {x : ℝ} (hx : |x|≤4) (e k : ℕ) (hk : 20≤k) :
    2*|term x e (k+1)|≤|term x e k| := by
  rw [advance,abs_div,abs_mul,abs_neg,abs_mul]
  let a := ((2*k+e+1:ℕ):ℝ)
  let b := ((2*k+e+2:ℕ):ℝ)
  have ha : 40≤a := by dsimp only [a]; exact_mod_cast (by omega : 40≤2*k+e+1)
  have hb : 40≤b := by dsimp only [b]; exact_mod_cast (by omega : 40≤2*k+e+2)
  have hh := mul_le_mul ha hb (by norm_num : (0:ℝ)≤40) (by linarith : 0≤a)
  change 2*(|term x e k| * (|x| * |x|)/|a*b|)≤_
  rw [abs_of_pos (by nlinarith only [hh]:0<a*b),←mul_div_assoc,div_le_iff₀ (by nlinarith only [hh]:0<a*b)]
  have xx := mul_le_mul hx hx (abs_nonneg x) (by norm_num : (0:ℝ)≤4)
  have hbound : 2*(|x| * |x|) ≤ a*b := by linarith only [xx,hh]
  linarith only [mul_le_mul_of_nonneg_left hbound (abs_nonneg (term x e k))]

private theorem tail {x y : ℝ} (e : ℕ) (hx : |x|≤4) (H : HasSum (term x e) y) :
    |y- ∑ j∈Finset.range 20,term x e j| ≤ 2*|term x e 20| := by
  have finiteTail (n : ℕ) :
      |∑ j∈Finset.range n,term x e (20+j)| + 2*|term x e (20+n)| ≤ 2*|term x e 20| := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have tr := abs_add_le (∑ j∈Finset.range n,term x e (20+j)) (term x e (20+n))
      have shrink' := shrink hx e (20+n) (by omega)
      change _ + 2*|term x e ((20+n)+1)|≤_
      linarith only [tr,shrink',ih]
  have hh : Tendsto (fun n : ℕ => ∑ j∈Finset.range (20+n),term x e j) atTop (𝓝 y) :=
    H.tendsto_sum_nat.comp (tendsto_atTop_mono (fun i => Nat.le_add_left i 20) tendsto_id)
  have Hlim := (hh.sub (tendsto_const_nhds (x:= ∑ j∈Finset.range 20,term x e j))).abs
  apply le_of_tendsto' Hlim
  intro n
  dsimp only
  rw [Finset.sum_range_add,add_sub_cancel_left]
  linarith only [finiteTail n,abs_nonneg (term x e (20+n))]

private theorem leading {x : ℝ} (hx : |x|≤4) (e : ℕ) :
    |term x e 20|≤ (4:ℝ)^(40+e)/(Nat.factorial (40+e):ℝ) := by
  unfold term
  rw [abs_div,abs_mul,abs_pow,abs_pow,abs_of_nonneg (by positivity : 0≤(Nat.factorial (2*20+e):ℝ))]
  norm_num only [abs_neg,abs_one,one_pow,one_mul]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx _) (by positivity)

theorem cos_remainder {x : ℝ} (hx : |x|≤4) :
    |cos x-∑ j∈Finset.range 20,term x 0 j| ≤ 1/295147905179352825856 := by
  have HH : HasSum (term x 0) (cos x) := by simpa [term] using Real.hasSum_cos x
  apply (tail 0 hx HH).trans
  have h := mul_le_mul_of_nonneg_left (leading hx 0) (by norm_num : (0:ℝ)≤2)
  exact h.trans (by norm_num [Nat.factorial])

theorem sin_remainder {x : ℝ} (hx : |x|≤4) :
    |sin x-∑ j∈Finset.range 20,term x 1 j| ≤ 1/295147905179352825856 := by
  have HH : HasSum (term x 1) (sin x) := by simpa [term] using Real.hasSum_sin x
  apply (tail 1 hx HH).trans
  have h := mul_le_mul_of_nonneg_left (leading hx 1) (by norm_num : (0:ℝ)≤2)
  exact h.trans (by norm_num [Nat.factorial])

#print axioms cos_remainder
#print axioms sin_remainder
end
end FiniteGeometryTrig

