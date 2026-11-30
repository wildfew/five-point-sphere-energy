import FiniteCoverDomain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace FiniteGeometryTaylor
open FiniteCover Real
noncomputable section

def linearPart (g : List (Nat × ℝ)) (d : Nat → ℝ) : ℝ :=
  (g.map (fun v => v.2*d v.1)).sum

/-- The center value and input value are exact real correlators. The coefficient
list follows the replay order, allowing gradient cancellation across terms. -/
structure ValidTerm (T : TaylorTerm) (anchor : Bool) (value center : ℝ) (offset : Nat→ℝ) where
  grad : List (Nat × ℝ)
  centerEnclosed : T.center.Encloses center
  gradEnclosed : List.Forall₂ (fun (a : Nat×Iv) (b : Nat×ℝ) =>
    a.1=b.1 ∧ a.2.Encloses b.2) T.grad grad
  residual : |value-center-linearPart grad offset|≤decode T.err
  anchorLower : anchor=true → 0≤value-center-linearPart grad offset

def midpointInt (b : Box) (j : Nat) : Int := (b[j]!.lo+b[j]!.hi)/2
def widthInt (b : Box) (j : Nat) : Int := b[j]!.hi-midpointInt b j
def midpointReal (b : Box) (j : Nat) := decode (midpointInt b j)
def coordinate (x : Point) (j : Nat) : ℝ := if h : j<4 then x ⟨j,h⟩ else 0
def offset (b : Box) (x : Point) (j : Nat) := coordinate x j-midpointReal b j

/-- Order used by the actual seven-entry Taylor array, including edge 02 before 12. -/
def correlator (x : Nat→ℝ) : Nat→ℝ
  | 0 => 2*(x 0)^2-1
  | 1 => -(x 0)*cos (x 1)
  | 2 => x 0*sin (x 1+x 2)
  | 3 => x 0*sin (x 3-x 1)
  | 4 => -sin (x 2)
  | 5 => -sin (x 3)
  | _ => -cos (x 2+x 3)

end
end FiniteGeometryTaylor

