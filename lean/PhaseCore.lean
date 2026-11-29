import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace FivePhase

/-- The equal-weight limiting objective, including its four constant links. -/
def energy (c a b : ℝ) : ℝ :=
  4 + 2 * Real.exp (-a) + 2 * Real.exp (-b) + 4 * Real.exp (c*a*b)

theorem energy_comm (c a b : ℝ) : energy c a b = energy c b a := by
  unfold energy
  rw [show c*a*b = c*b*a by ring]
  ring

private theorem exp_cancel (a : ℝ) : Real.exp a * Real.exp (-a) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- The elementary Taylor estimate needed to exclude off-diagonal
stationary values below the escape energy. -/
theorem exp_small_upper {a : ℝ} (ha : 0 ≤ a) (h1 : a ≤ 1) :
    Real.exp a ≤ 1+a+a^2*(1-Real.exp (-a)/2) := by
  have h := Real.exp_bound' ha h1 (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have hn : Real.exp (-a) ≤ 1-a/2 := by
    apply (mul_le_mul_iff_of_pos_left (Real.exp_pos a)).mp
    rw [exp_cancel]
    have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp a)
        (show 0 ≤ 1-a/2 by linarith)
    nlinarith only [hm, mul_nonneg ha (sub_nonneg.mpr h1)]
  have hm := mul_le_mul_of_nonneg_left hn (sq_nonneg a)
  nlinarith only [h, hm, mul_nonneg ha (sq_nonneg a)]

/-- At an unequal positive stationary pair the product of the two depths
is at most one. This is the logarithmic-mean/geometric-mean inequality
in the coordinates adapted to this model. -/
theorem unequal_product {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hbalance : a * Real.exp (-a) = b * Real.exp (-b)) :
    a*b ≤ 1 := by
  let t := (b-a)/2
  let E := Real.exp t
  have ht : 0 < t := by dsimp [t]; linarith
  have hE : 1 < E := Real.one_lt_exp_iff.mpr ht
  have hEsq : E*E = Real.exp (b-a) := by
    dsimp [E,t]
    rw [← Real.exp_add]
    congr 1
    ring
  have hb : a*(E*E) = b := by
    have hh := congrArg (fun z : ℝ => z * Real.exp b) hbalance
    simp only at hh
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add] at hh
    simpa [hEsq, neg_add_cancel, show -a+b=b-a by ring] using hh
  have hs := (Real.self_le_sinh_iff.mpr ht.le)
  rw [Real.sinh_eq] at hs
  have hmul := mul_le_mul_of_nonneg_right hs (le_of_lt (Real.exp_pos t))
  have he : Real.exp (-t)*Real.exp t = 1 := by
    rw [mul_comm, exp_cancel]
  have hmid : (b-a)*E ≤ E*E-1 := by
    dsimp [E]
    dsimp [t] at hmul he ⊢
    nlinarith only [hmul,he]
  have hpos : 0 < E*E-1 := by nlinarith [sq_nonneg (E-1)]
  have hle : a*E ≤ 1 := by
    apply (mul_le_mul_iff_of_pos_right hpos).mp
    calc
      a*E*(E*E-1) = (b-a)*E := by rw [← hb]; ring
      _ ≤ _ := by simpa using hmid
  have hnon : 0 ≤ a*E := mul_nonneg ha.le (by linarith)
  rw [← hb]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (by linarith : 0 ≤ 1+a*E)]

/-- An unequal positive stationary pair cannot beat the escape energy.
The two hypotheses are the partial derivative equations, stripped of
their common positive factors. -/
theorem unequal_stationary_strict {c a b : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hab : a < b) (hbalance : a*Real.exp (-a) = b*Real.exp (-b))
    (hratio : 2*(c*a*b)*Real.exp (c*a*b) = a*Real.exp (-a)) :
    10 < energy c a b := by
  let r := c*a*b
  have hb : 0 < b := lt_trans ha hab
  have hr : 0 < r := mul_pos (mul_pos hc ha) hb
  have hprod := unequal_product ha hab hbalance
  have h1 : a ≤ 1 := by
    by_contra! h
    nlinarith [mul_pos ha (sub_pos.mpr hab), mul_pos (sub_pos.mpr h) (by linarith : 0 < a+1)]
  have hratio' : 2*r*Real.exp r = a*Real.exp (-a) := hratio
  have hdiv : 2*r = a*Real.exp (-a)*Real.exp (-r) := by
    rw [← hratio', mul_assoc (2*r), exp_cancel, mul_one]
  have hrle : 2*r ≤ a*Real.exp (-a) := by
    rw [← hratio']
    have hp := Real.one_le_exp_iff.mpr hr.le
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hp)]
  have hB : a^2*Real.exp (-a) ≤ Real.exp (-b) := by
    apply (mul_le_mul_iff_of_pos_left hb).mp
    calc
      b*(a^2*Real.exp (-a)) = (a*b)*(a*Real.exp (-a)) := by ring
      _ ≤ 1*(a*Real.exp (-a)) :=
        mul_le_mul_of_nonneg_right hprod (mul_nonneg ha.le (Real.exp_pos _).le)
      _ = b*Real.exp (-b) := by simpa using hbalance
  have hT := mul_le_mul_of_nonneg_right (exp_small_upper ha.le h1) (Real.exp_pos (-a)).le
  rw [exp_cancel] at hT
  have hrN := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-r))
      (mul_nonneg ha.le (Real.exp_pos (-a)).le)
  have hrA := mul_le_mul_of_nonneg_left hrle
      (mul_nonneg ha.le (Real.exp_pos (-a)).le)
  change 10 < 4 + 2*Real.exp (-a) + 2*Real.exp (-b) + 4*Real.exp r
  nlinarith only [hT,hB,hdiv,hrN,hrA,Real.add_one_lt_exp hr.ne']

theorem unequal_stationary_bound {c a b : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hab : a < b) (hbalance : a*Real.exp (-a) = b*Real.exp (-b))
    (hratio : 2*(c*a*b)*Real.exp (c*a*b) = a*Real.exp (-a)) :
    10 ≤ energy c a b := (unequal_stationary_strict hc ha hab hbalance hratio).le

end FivePhase

#print axioms FivePhase.unequal_stationary_bound
