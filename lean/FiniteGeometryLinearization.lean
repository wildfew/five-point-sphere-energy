import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FiniteGeometryTrig
open Set Real
noncomputable section

private theorem pathTaylor {f fp fpp : ℝ→ℝ} (hC : ContDiff ℝ 2 f)
    (hd : ∀ y, HasDerivAt f (fp y) y) (hdd : ∀ y, HasDerivAt fp (fpp y) y)
    {B : ℝ} (hbound : ∀ y, |fpp y|≤B) : |f 1-f 0-fp 0|≤B/2 := by
  obtain ⟨y,hy,hh⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f:=f) (n:=1)
    (show (0:ℝ)<1 by norm_num) hC.contDiffOn
  have hx : derivWithin f (Icc 0 1) 0 = fp 0 :=
    (hd 0).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1)) _ (by simp))
  have he : taylorWithinEval f 1 (Icc 0 1) 0 1=f 0+fp 0 := by
    rw [show 1=0+1 by decide,taylorWithinEval_succ]
    simp [iteratedDerivWithin_one,hx]
  have hder : iteratedDeriv (1+1) f y=fpp y := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,show deriv f=fp from funext (fun a => (hd a).deriv)]
    exact (hdd y).deriv
  rw [he,hder] at hh
  norm_num [Nat.factorial] at hh
  rw [show f 1-f 0-fp 0=fpp y/2 by linarith only [hh],abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  exact div_le_div_of_nonneg_right (hbound _) (by norm_num)

theorem sin_linear (x d : ℝ) : |sin (x+d)-sin x-cos x*d|≤d^2/2 := by
  let f (y : ℝ) := sin (x+d*y)
  let fp (y : ℝ) := cos (x+d*y)*d
  let fpp (y : ℝ) := -(sin (x+d*y))*d^2
  have base (y : ℝ) : HasDerivAt (fun t : ℝ => x+d*t) d y := by
    simpa using (((hasDerivAt_id y).const_mul d).const_add x)
  have df (y : ℝ) : HasDerivAt f (fp y) y := (Real.hasDerivAt_sin _).comp y (base y)
  have ddf (y : ℝ) : HasDerivAt fp (fpp y) y := by
    have dh := ((Real.hasDerivAt_cos _).comp y (base y)).mul_const d
    convert dh using 1 <;> dsimp [fp,fpp] <;> ring
  have bound (y : ℝ) : |fpp y|≤d^2 := by
    dsimp only [fpp]
    rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg d)]
    simpa using mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (sq_nonneg d)
  simpa [f,fp] using pathTaylor (f:=f) (by dsimp [f]; fun_prop) df ddf bound

theorem cos_linear (x d : ℝ) : |cos (x+d)-cos x+sin x*d|≤d^2/2 := by
  have hh := sin_linear (x+π/2) d
  rw [show x+π/2+d=(x+d)+π/2 by ring,Real.sin_add_pi_div_two,Real.sin_add_pi_div_two,
    Real.cos_add_pi_div_two,neg_mul,sub_neg_eq_add] at hh
  exact hh

theorem sin_lipschitz (x d : ℝ) : |sin (x+d)-sin x|≤|d| := by
  rw [Real.sin_sub_sin]
  have h := mul_le_mul (Real.abs_sin_le_abs (x:=(x+d-x)/2)) (Real.abs_cos_le_one ((x+d+x)/2))
    (abs_nonneg _) (abs_nonneg _)
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  rw [show x+d-x=d by ring,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at h
  rw [show x+d-x=d by ring]
  linarith only [h]

theorem cos_lipschitz (x d : ℝ) : |cos (x+d)-cos x|≤|d| := by
  have h := sin_lipschitz (x+π/2) d
  rw [show x+π/2+d=(x+d)+π/2 by ring,Real.sin_add_pi_div_two,Real.sin_add_pi_div_two] at h
  exact h

private theorem product_error {v w q x d u : ℝ} (hu : 0≤u)
    (ht : |v-w-q*d|≤d^2/2) (hl : |v-w|≤|d|) :
    |(u+x)*v-u*w-x*w-u*q*d|≤u*d^2/2+|x| * |d| := by
  rw [show (u+x)*v-u*w-x*w-u*q*d=u*(v-w-q*d)+x*(v-w) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hu]
  linarith only [mul_le_mul_of_nonneg_left ht hu,mul_le_mul_of_nonneg_left hl (abs_nonneg x)]

theorem sin_radial {u : ℝ} (hu : 0≤u) (du a d : ℝ) :
    |(u+du)*sin (a+d)-u*sin a-du*sin a-u*cos a*d|≤u*d^2/2+|du| * |d| :=
  product_error hu (sin_linear a d) (sin_lipschitz a d)

theorem cos_radial {u : ℝ} (hu : 0≤u) (du a d : ℝ) :
    |(u+du)*cos (a+d)-u*cos a-du*cos a+u*sin a*d|≤u*d^2/2+|du| * |d| := by
  have h := product_error (q:=-sin a) (x:=du) hu (by simpa only [neg_mul,sub_neg_eq_add] using cos_linear a d)
    (cos_lipschitz a d)
  convert h using 2 <;> ring

#print axioms sin_linear
#print axioms cos_radial
end
end FiniteGeometryTrig

