import SquareFrame
import TriangleLimit

open SphereFive FiveScale FiveSquareFrame FiveTriangle
namespace FiveShapes
noncomputable section

@[simp] theorem coords_config (W : Array5) (i : Fin 5) (j : Fin 3) :
    coordinates (config W) i j = W i j := by fin_cases i <;> fin_cases j <;> rfl

def Tri (W : Array5) : Prop := ∃ u : Fin 3 → ℝ,
  (∀ j, 0<u j) ∧ (∑ j, u j = 1) ∧
  (∀ i, (∑ j, u j * dot (vertex (config W) i) (vertex (config W) j))=0) ∧
  (∀ j, dot (vertex (config W) j) (vertex (config W) j)=1) ∧
  (∀ i j, i≠j → dot (vertex (config W) i) (vertex (config W) j)≤0) ∧
  dot (config W).a (config W).a=1 ∧ dot (config W).a (config W).b = -1 ∧
  ∀ i, dot (config W).a (vertex (config W) i)=0

end
end FiveShapes

