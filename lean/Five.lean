import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FivePoint

noncomputable section

abbrev K : ℕ := 1000000
abbrev x : ℝ := -(1/1000000)
abbrev y : ℝ := -(1/8)
def H (p : ℕ) (t : ℝ) : ℝ := 1 / (1-t)^p
def law (t : ℝ) : ℝ := H 20 t + H K t
def witnessEnergy : ℝ :=
  2*law x + 2*law y + law (2*x^2-1) + law (2*y^2-1) + 4*law (x*y)
def squareEnergy (z : ℝ) : ℝ := 4*law z + 4*law (z^2) + 2*law (2*z^2-1)
def bipyramidEnergy : ℝ := 6*law 0+3*law (-(1/2))+law (-1)

private theorem positiveH (p : ℕ) {t : ℝ} (ht : t<1) : 0 < H p t := by
  unfold H
  exact one_div_pos.mpr (pow_pos (by linarith : 0 < 1-t) p)

private theorem tangentH (p : ℕ) {t : ℝ} (ht : t<1) : 1 + p*t ≤ H p t := by
  have h0 : 0 < 1-t := by linarith
  have hu : 0 < 1/(1-t) := one_div_pos.mpr h0
  have hr : 1+t ≤ 1/(1-t) := (le_div_iff₀ h0).2 (by nlinarith [sq_nonneg t])
  have hb := one_add_mul_le_pow (show -(2:ℝ) ≤ 1/(1-t)-1 by linarith) p
  rw [show 1+(1/(1-t)-1) = 1/(1-t) by ring, div_pow, one_pow] at hb
  have hstep := mul_le_mul_of_nonneg_left (show t ≤ 1/(1-t)-1 by linarith)
    (Nat.cast_nonneg p : (0:ℝ) ≤ p)
  exact (add_le_add_left hstep 1).trans hb

private theorem fromDen (p : ℕ) {t d : ℝ} (hp : 0<d) (hd : d≤(1-t)^p) :
    H p t ≤ 1/d := one_div_le_one_div_of_le hp hd

private theorem xSoft : H 20 x ≤ 1 := by norm_num [H,x]

private theorem xHard : H K x ≤ 4/9 := by
  have hh := one_add_mul_le_pow (show -(2:ℝ) ≤ 1/1000000 by norm_num) 500000
  simp only [Nat.cast_ofNat] at hh
  have hh' : 3/2 ≤ (1+(1:ℝ)/1000000)^500000 := by
    calc
      (3/2:ℝ) = 1+(500000:ℝ)*(1/1000000) := by norm_num
      _ ≤ _ := hh
  have hs : (9/4:ℝ) ≤ ((1+1/1000000)^500000)^2 := by
    calc
      (9/4:ℝ) = (3/2:ℝ)^2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hh' 2
  have hbig : (9/4:ℝ) ≤ (1-x)^K := by
    rw [show (1-x) = 1+(1:ℝ)/1000000 by norm_num [x]]
    simpa only [← pow_mul] using hs
  convert fromDen K (by norm_num : (0:ℝ)<9/4) hbig using 1
  norm_num

private theorem ySoft : H 20 y ≤ 1/10 := by norm_num [H,y]

private theorem yHard : H K y ≤ 1/1000 := by
  apply fromDen K (by norm_num)
  exact le_trans (by norm_num [y] : (1000:ℝ) ≤ (1-y)^100)
    (pow_le_pow_right₀ (by norm_num [y]) (by decide : 100 ≤ K))

private theorem opposite (p : ℕ) (hp : 20 ≤ p) (t : ℝ) (ht : t ≤ -(9/10)) :
    H p t ≤ 1/1000 := by
  apply fromDen p (by norm_num)
  calc
    (1000:ℝ) ≤ (19/10:ℝ)^20 := by norm_num
    _ ≤ (1-t)^20 := pow_le_pow_left₀ (by norm_num) (by linarith) _
    _ ≤ (1-t)^p := pow_le_pow_right₀ (by linarith) hp

private theorem crossHard : H K (x*y) ≤ 8/7 := by
  have hh := one_add_mul_le_pow (show -(2:ℝ) ≤ -(x*y) by norm_num [x,y]) K
  rw [← sub_eq_add_neg] at hh
  have h' : (7/8:ℝ) ≤ (1-x*y)^K := by
    convert hh using 1
    norm_num [x,y,K]
  convert fromDen K (by norm_num : (0:ℝ)<7/8) h' using 1
  norm_num

private theorem crossSoft : H 20 (x*y) ≤ 1001/1000 := by norm_num [H,x,y]

theorem witness_bound : witnessEnergy < 117/10 := by
  unfold witnessEnergy law
  have ha : 2*x^2-1 ≤ -(9/10) := by norm_num [x]
  have hb : 2*y^2-1 ≤ -(9/10) := by norm_num [y]
  linarith [xSoft,xHard,ySoft,yHard,crossSoft,crossHard,
    opposite 20 (by decide) _ ha, opposite K (by decide) _ ha,
    opposite 20 (by decide) _ hb, opposite K (by decide) _ hb]

theorem square_bound (z : ℝ) (h₁ : -1<z) (h₂ : z<1) :
    (59/5:ℝ) ≤ squareEnergy z := by
  have hpos := mul_pos (show 0<z+1 by linarith) (show 0<1-z by linarith)
  have hs : z^2<1 := by nlinarith
  have ho : 2*z^2-1<1 := by linarith
  have ht := tangentH 20 h₂
  have hu := tangentH K hs
  have hv := tangentH 20 hs
  norm_num only [K,Nat.cast_ofNat] at hu ht hv
  unfold squareEnergy law
  have hq := sq_nonneg (1000*z+1/100)
  nlinarith [positiveH K h₂, positiveH 20 ho, positiveH K ho, sq_nonneg z]

theorem bipyramid_bound : (12:ℝ) < bipyramidEnergy := by
  have hz : law 0 = 2 := by norm_num [law,H]
  unfold bipyramidEnergy law at *
  linarith [positiveH 20 (by norm_num : (-(1/2):ℝ)<1),
    positiveH K (by norm_num : (-(1/2):ℝ)<1),
    positiveH 20 (by norm_num : (-1:ℝ)<1), positiveH K (by norm_num : (-1:ℝ)<1)]

theorem simultaneous_exclusion (z : ℝ) (h₁ : -1 < z) (h₂ : z < 1) :
    witnessEnergy < squareEnergy z ∧ witnessEnergy < bipyramidEnergy := by
  constructor <;> linarith [witness_bound, square_bound z h₁ h₂, bipyramid_bound]

#print axioms simultaneous_exclusion
end
end FivePoint
