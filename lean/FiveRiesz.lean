import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring

namespace FiveRiesz

noncomputable def powerKernel (n : ℕ) (d : ℝ) : ℝ := 1 / d ^ n

theorem powerTangent (n : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    powerKernel n x * (1 + (n : ℝ) * (1 - y / x)) ≤ powerKernel n y := by
  have hr : 1 - y / x ≤ x / y - 1 := by
    field_simp
    nlinarith [sq_nonneg (x-y)]
  have hs := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ x/y by linarith [div_pos hx hy]) n
  have ht : 1 + (n : ℝ) * (1-y/x) ≤ (x/y)^n := by
    refine le_trans ?_ hs
    gcongr
  rw [div_pow] at ht
  dsimp [powerKernel]
  calc
    _ ≤ (1/x^n) * (x^n/y^n) := by gcongr
    _ = _ := by field_simp

noncomputable def mixture (t : ℝ) : ℝ :=
  powerKernel 10 (1-t) + powerKernel 64 (1-t) / 3

/-- Unordered-pair energy for two orthogonal opposite-azimuth pairs at heights -x,-y. -/
noncomputable def pairs (x y : ℝ) : ℝ :=
  2*mixture (-x) + 2*mixture (-y) + 4*mixture (x*y) +
    mixture (2*x^2-1) + mixture (2*y^2-1)

theorem candidateUpper : pairs (1/50) (1/5) < 8041/1000 := by
  norm_num [pairs, mixture, powerKernel]

theorem bipyramidLower : 8053/1000 < pairs 0 (1/2) := by
  norm_num [pairs, mixture, powerKernel]

noncomputable def oppWeight (n : ℕ) : ℝ := 4 + 2/(2:ℝ)^n
noncomputable def squarePart (n : ℕ) (r : ℝ) : ℝ :=
  4*powerKernel n (1+r) + oppWeight n*powerKernel n (1-r^2)

theorem squareIdentity (r : ℝ) :
   pairs r r = squarePart 10 r + squarePart 64 r/3 := by
  dsimp [pairs, mixture, squarePart, oppWeight, powerKernel]
  rw [show 1-(2*r^2-1) = 2*(1-r^2) by ring]
  rw [show r*r = r^2 by ring, sub_neg_eq_add]
  simp only [mul_pow, one_div, mul_inv_rev]
  generalize ((1+r)^10)⁻¹ = v₁
  generalize ((1+r)^64)⁻¹ = v₂
  generalize ((1-r^2)^10)⁻¹ = v₃
  generalize ((1-r^2)^64)⁻¹ = v₄
  ring

noncomputable def support (n : ℕ) (c r : ℝ) : ℝ :=
  4 * powerKernel n (1+c) * (1+n*(1-(1+r)/(1+c))) +
  oppWeight n * powerKernel n (1-c^2) * (1+n*(1-(1-r^2)/(1-c^2)))

theorem supportLower (n : ℕ) {r : ℝ} (hr : -1 < r) (hr' : r < 1) :
    support n (1/15) r ≤ squarePart n r := by
  have hp : 0 < 1 + r := by linarith
  have hq : 0 < 1 - r^2 := by nlinarith [mul_pos (sub_pos.mpr hr') hp]
  have ha := powerTangent n (x:=1+1/15) (by norm_num) hp
  have hb := powerTangent n (x:=1-(1/15)^2) (by norm_num) hq
  have hd : 0 < oppWeight n := by dsimp [oppWeight]; positivity
  dsimp [squarePart, support]
  linarith only [ha, mul_le_mul_of_nonneg_left hb hd.le]

theorem polynomialBound (r : ℝ) :
    8076/1000 < support 10 (1/15) r + support 64 (1/15) r/3 := by
  let q (v : ℝ) := support 10 (1/15) v + support 64 (1/15) v/3
  let a := (q 1 + q (-1) - 2*q 0) / 2
  let b := (q 1 - q (-1)) / 2
  let c := q 0 - 8076/1000
  have hid : q r - 8076/1000 = a*r^2+b*r+c := by
    dsimp [q,a,b,c,support,powerKernel,oppWeight]
    ring
  have ha : 0 < a := by norm_num [a,q,support,powerKernel,oppWeight]
  have hdisc : b^2 < 4*a*c := by norm_num [a,b,c,q,support,powerKernel,oppWeight]
  have hquad : 0 < a*r^2+b*r+c := by
    have he : 0 < 4*a*(a*r^2+b*r+c) := by nlinarith only [sq_nonneg (2*a*r+b),hdisc]
    exact pos_of_mul_pos_right he (by linarith)
  change 8076/1000 < q r
  linarith

theorem squareLower {r : ℝ} (hr : -1 < r) (hr' : r < 1) :
    8076/1000 < pairs r r := by
  rw [squareIdentity]
  linarith only [polynomialBound r, supportLower 10 hr hr', supportLower 64 hr hr']

abbrev Point := ℝ × ℝ × ℝ

noncomputable def dot (a b : Point) : ℝ :=
  a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2

noncomputable def fiveEnergy (a b c d e : Point) : ℝ :=
  mixture (dot a b)+mixture (dot a c)+mixture (dot a d)+mixture (dot a e)+
  mixture (dot b c)+mixture (dot b d)+mixture (dot b e)+
  mixture (dot c d)+mixture (dot c e)+mixture (dot d e)

noncomputable def pole : Point := (0,0,1)
noncomputable def east (x : ℝ) : Point := (Real.sqrt (1-x^2),0,-x)
noncomputable def west (x : ℝ) : Point := (-Real.sqrt (1-x^2),0,-x)
noncomputable def front (y : ℝ) : Point := (0,Real.sqrt (1-y^2),-y)
noncomputable def back (y : ℝ) : Point := (0,-Real.sqrt (1-y^2),-y)

noncomputable def configurationEnergy (x y : ℝ) : ℝ :=
  fiveEnergy pole (east x) (west x) (front y) (back y)

theorem onSphere (x y : ℝ) (hx : 0 ≤ 1-x^2) (hy : 0 ≤ 1-y^2) :
    dot pole pole = 1 ∧ dot (east x) (east x) = 1 ∧ dot (west x) (west x) = 1 ∧
      dot (front y) (front y) = 1 ∧ dot (back y) (back y) = 1 := by
  have h₁ := Real.sq_sqrt hx
  have h₂ := Real.sq_sqrt hy
  dsimp [dot,pole,east,west,front,back]
  constructor <;> [norm_num; skip]
  exact ⟨by nlinarith only [h₁],by nlinarith only [h₁],
         by nlinarith only [h₂],by nlinarith only [h₂]⟩

theorem coordinateEnergy (x y : ℝ) (hx : 0 ≤ 1-x^2) (hy : 0 ≤ 1-y^2) :
    configurationEnergy x y = pairs x y := by
  dsimp [configurationEnergy,fiveEnergy,pole,east,west,front,back,dot,pairs]
  simp only [zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_neg,neg_mul,neg_neg,neg_zero]
  rw [show -(√(1-x^2)*√(1-x^2)) + x*x = 2*x^2-1 by nlinarith only [Real.sq_sqrt hx]]
  rw [show -(√(1-y^2)*√(1-y^2)) + y*y = 2*y^2-1 by nlinarith only [Real.sq_sqrt hy]]
  ring

theorem coordinateCounterexample :
    configurationEnergy (1/50) (1/5) < configurationEnergy 0 (1/2) ∧
      ∀ r : ℝ, -1 < r → r < 1 →
          configurationEnergy (1/50) (1/5) < configurationEnergy r r := by
  rw [coordinateEnergy (1/50) (1/5) (by norm_num) (by norm_num),
    coordinateEnergy 0 (1/2) (by norm_num) (by norm_num)]
  constructor
  · linarith only [candidateUpper,bipyramidLower]
  · intro r hr hr'
    have h : 0 ≤ 1-r^2 := by nlinarith [mul_pos (sub_pos.mpr hr') (show 0 < 1+r by linarith)]
    rw [coordinateEnergy r r h h]
    linarith only [candidateUpper,squareLower hr hr']

end FiveRiesz

#print axioms FiveRiesz.squareLower
#print axioms FiveRiesz.candidateUpper
#print axioms FiveRiesz.bipyramidLower
#print axioms FiveRiesz.onSphere
#print axioms FiveRiesz.coordinateCounterexample
