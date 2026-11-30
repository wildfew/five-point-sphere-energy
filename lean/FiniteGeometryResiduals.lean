import FiniteGeometryTaylorSpec
import FiniteGeometryLinearization
import Mathlib.Tactic.Ring

namespace FiniteGeometryTaylor
open FiniteCover FiniteGeometryTrig Real
noncomputable section

def gradient (p : Nat→ℝ) : Nat→List (Nat×ℝ)
  | 0 => [(0,4*p 0)]
  | 1 => [(0,-cos (p 1)),(1,p 0*sin (p 1))]
  | 2 => [(0,sin (p 1+p 2)),(1,p 0*cos (p 1+p 2)),(2,p 0*cos (p 1+p 2))]
  | 3 => [(0,sin (p 3-p 1)),(1,-(p 0*cos (p 3-p 1))),(3,p 0*cos (p 3-p 1))]
  | 4 => [(2,-cos (p 2))]
  | 5 => [(3,-cos (p 3))]
  | _ => [(2,sin (p 2+p 3)),(3,sin (p 2+p 3))]

def prodError (u du w : ℝ) := u*w^2/2+du*w

def errorBound (p w : Nat→ℝ) : Nat→ℝ
  | 0 => 2*(w 0)^2
  | 1 => prodError (p 0) (w 0) (w 1)
  | 2 => prodError (p 0) (w 0) (w 1+w 2)
  | 3 => prodError (p 0) (w 0) (w 1+w 3)
  | 4 => (w 2)^2/2
  | 5 => (w 3)^2/2
  | _ => (w 2+w 3)^2/2

private theorem boundProd {u du d D W : ℝ} (hu : 0≤u) (hd : |du|≤D) (hw : |d|≤W) :
    u*d^2/2+|du| * |d|≤prodError u D W := by
  have pw := mul_le_mul hw hw (abs_nonneg _) ((abs_nonneg _).trans hw)
  rw [←sq, sq_abs] at pw
  have dw := mul_le_mul hd hw (abs_nonneg _) ((abs_nonneg _).trans hd)
  unfold prodError
  linarith only [mul_le_mul_of_nonneg_left pw hu,dw]

private theorem boundSquare {d D : ℝ} (h : |d|≤D) : d^2/2≤D^2/2 := by
  have p := mul_le_mul h h (abs_nonneg _) ((abs_nonneg _).trans h)
  rw [←sq,sq_abs] at p
  linarith only [p]

private theorem widthAdd {x y X Y : ℝ} (hx : |x|≤X) (hy : |y|≤Y) : |x+y|≤X+Y :=
  (abs_add_le _ _).trans (add_le_add hx hy)

/-- The exact linear coefficients and residuals of the seven correlations in
the exterior replay. Angular increments and heights have arbitrary signs. -/
theorem residuals (p d w : Nat→ℝ) (hu : 0≤p 0) (hw : ∀ j : Fin 4, |d j|≤w j) (i : Fin 7) :
    |correlator (fun j=>p j+d j) i-correlator p i-linearPart (gradient p i) d|≤
      errorBound p w i := by
  fin_cases i
  · change |(2*(p 0+d 0)^2-1)-(2*(p 0)^2-1)-linearPart [(0,4*p 0)] d|≤2*(w 0)^2
    simp only [linearPart,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [show 2*(p 0+d 0)^2-1-(2*(p 0)^2-1)-4*p 0*d 0=2*(d 0)^2 by ring,
      abs_of_nonneg (by positivity)]
    have hh : (d 0)^2/2≤(w 0)^2/2 := boundSquare (hw 0)
    linarith only [hh]
  · have hh := (cos_radial hu (d 0) (p 1) (d 1)).trans (boundProd hu (hw 0) (hw 1))
    simp only [correlator,gradient,linearPart,errorBound,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [←abs_neg] at hh
    convert hh using 2 <;> ring
  · have hh := (sin_radial hu (d 0) (p 1+p 2) (d 1+d 2)).trans (boundProd hu (hw 0) (widthAdd (hw 1) (hw 2)))
    simp only [correlator,gradient,linearPart,errorBound,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [show p 1+d 1+(p 2+d 2)=(p 1+p 2)+(d 1+d 2) by ring]
    convert hh using 2 <;> ring
  · have width : |d 3-d 1|≤w 1+w 3 := by
      have := widthAdd (hw 3) (show |-d 1|≤w 1 by simpa using hw 1)
      simpa [sub_eq_add_neg,add_comm (w 1)] using this
    have hh := (sin_radial hu (d 0) (p 3-p 1) (d 3-d 1)).trans (boundProd hu (hw 0) width)
    simp only [correlator,gradient,linearPart,errorBound,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [show p 3+d 3-(p 1+d 1)=(p 3-p 1)+(d 3-d 1) by ring]
    convert hh using 2 <;> ring
  · have hh := (sin_linear (p 2) (d 2)).trans (boundSquare (hw 2))
    simp only [correlator,gradient,linearPart,errorBound,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [←abs_neg] at hh
    convert hh using 2 <;> ring
  · have hh := (sin_linear (p 3) (d 3)).trans (boundSquare (hw 3))
    simp only [correlator,gradient,linearPart,errorBound,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [←abs_neg] at hh
    convert hh using 2 <;> ring
  · have hh := (cos_linear (p 2+p 3) (d 2+d 3)).trans (boundSquare (widthAdd (hw 2) (hw 3)))
    simp only [correlator,gradient,linearPart,errorBound,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [show p 2+d 2+(p 3+d 3)=(p 2+p 3)+(d 2+d 3) by ring]
    rw [←abs_neg] at hh
    convert hh using 2 <;> ring

theorem anchor_lower (p d : Nat→ℝ) :
    0≤correlator (fun j=>p j+d j) 0-correlator p 0-linearPart (gradient p 0) d := by
  simp only [correlator,gradient,linearPart,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  nlinarith only [sq_nonneg (d 0)]

#print axioms residuals
end
end FiniteGeometryTaylor

