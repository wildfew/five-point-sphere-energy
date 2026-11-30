import FiniteTransverse
import Mathlib.Algebra.BigOperators.Fin

namespace FiniteFlatten
open FiveRiesz FiniteTransverse
noncomputable section

private theorem inverse_mono (n : ℕ) {x y k : ℝ} (h : x≤y) (hy : y<1) (hk : 0≤k) :
    k/(1-x)^n ≤ k/(1-y)^n := by
  apply div_le_div_of_nonneg_left hk (pow_pos (by linarith) _)
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

theorem slope_mono {x y : ℝ} (h : x≤y) (hy : y<1) : slope x≤slope y := by
  apply add_le_add <;> apply inverse_mono _ h hy <;> norm_num

theorem curvature_mono {x y : ℝ} (h : x≤y) (hy : y<1) : curvature x≤curvature y := by
  apply add_le_add <;> apply inverse_mono _ h hy <;> norm_num

private theorem core_pole {s q z h : ℝ} (hs : -(1/50)≤s) (hs' : s≤1/50)
    (hq : 0≤q) (hq' : q≤1) (norm : q^2+z^2=1) (hh : 9/10≤h^2)
    (hp : q*s+h*z<1) (hm : q*s-h*z<1) :
    2*mixture s+350*z^2 ≤ mixture (q*s+h*z)+mixture (q*s-h*z) := by
  have sr : s<1 := by linarith
  have v : -(1/50)≤q*s := by
    have k := mul_le_mul_of_nonneg_left hs hq
    linarith only [k,hq']
  have cur := curvature_mono v (show q*s<1 by linarith)
  have low : 400≤curvature (-(1/50)) := by norm_num [curvature]
  have high : slope (1/50) ≤ 100 := by norm_num [slope]
  have sb := (slope_mono hs' (by norm_num)).trans high
  have loss := mul_le_mul sb (max_le hs' (by norm_num : (0:ℝ)≤1/50))
    (le_max_right s 0) (by norm_num : (0:ℝ)≤100)
  have gain := mul_le_mul (low.trans cur) hh (by norm_num : (0:ℝ)≤9/10) ((by norm_num : (0:ℝ)≤400).trans (low.trans cur))
  have b := pole_bound (r:=s) (Q:=0) sr hq (le_refl _) hq' norm hp hm
  simp [FiniteTransverse.support] at b
  nlinarith only [b,mul_le_mul_of_nonneg_right loss (sq_nonneg z),
    mul_le_mul_of_nonneg_right gain (sq_nonneg z),sq_nonneg z]

private theorem core_edge {c q p z t : ℝ} (hc : c≤0) (hq : 0≤q) (hp : 0≤p)
    (hq' : q≤1) (hp' : p≤1) (hz : q^2+z^2=1) (ht : p^2+t^2=1) (he : q*p*c+z*t<1) :
    mixture c - 16*(z^2+t^2) ≤ mixture (q*p*c+z*t) := by
  have cc : c<1 := by linarith
  have upper : slope c≤32 := (slope_mono hc (by norm_num)).trans (by norm_num [slope])
  have b := edge_bound (r:=c) (Q:=0) cc (le_refl _) hq hp hq' hp' hz ht he
  simp [FiniteTransverse.support,max_eq_right hc] at b
  nlinarith only [b,mul_nonneg (slope_pos cc).le (sq_nonneg (z+t)),
    mul_le_mul_of_nonneg_right upper (add_nonneg (sq_nonneg z) (sq_nonneg t))]

def full (anchor h : ℝ) (s c q z : Fin 3 → ℝ) :=
  mixture anchor +
    (∑ i, (mixture (q i*s i+h*z i)+mixture (q i*s i-h*z i))) +
    ∑ i, mixture (q i*q (i+1)*c i+z i*z (i+1))

def planar (anchor : ℝ) (s c : Fin 3 → ℝ) :=
  mixture anchor + (∑ i, 2*mixture (s i)) + ∑ i, mixture (c i)

/-- All three heights vary independently. Under these explicit core estimates,
projection lowers the true ten-pair energy by at least 100 times their norm squared. -/
theorem height_gap (anchor h : ℝ) (s c q z : Fin 3 → ℝ)
    (hs : ∀ i, -(1/50)≤s i ∧ s i≤1/50) (hc : ∀ i, c i≤0)
    (hq : ∀ i, 0≤q i ∧ q i≤1) (norm : ∀ i, q i^2+z i^2=1) (hh : 9/10≤h^2)
    (hp : ∀ i, q i*s i+h*z i<1 ∧ q i*s i-h*z i<1)
    (he : ∀ i, q i*q (i+1)*c i+z i*z (i+1)<1) :
    planar anchor s c + 100*(∑ i, z i^2) ≤ full anchor h s c q z := by
  have p (i) := core_pole (hs i).1 (hs i).2 (hq i).1 (hq i).2 (norm i) hh (hp i).1 (hp i).2
  have e (i) := core_edge (hc i) (hq i).1 (hq (i+1)).1 (hq i).2 (hq (i+1)).2
    (norm i) (norm (i+1)) (he i)
  unfold planar full
  simp only [Fin.sum_univ_three]
  have step : (2:Fin 3)+1=0 := by decide
  have H₀ := e 0
  have H₁ := e 1
  have H₂ := e 2
  norm_num [step, show (1:Fin 3)+1=2 by decide] at H₀ H₁ H₂ ⊢
  linarith only [p 0,p 1,p 2,H₀,H₁,H₂,sq_nonneg (z 0),sq_nonneg (z 1),sq_nonneg (z 2)]

#print axioms height_gap
end
end FiniteFlatten
