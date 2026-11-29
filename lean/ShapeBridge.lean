import ShapeReduction
import GeometryLimitClassification

open FiveSquareFrame FiveGround
namespace FiveShapes

/-- Every possible five-point compactness limit admits one of the two geometric normal forms. -/
theorem classify (W : CoordinateArray) (hu : UnitRows W) (ho : ObtuseRows W) :
    ∃ σ : Equiv.Perm (Fin 5), Tri (W ∘ σ) ∨ AtSquare (config (W ∘ σ)) := by
  obtain ⟨σ,first,orth,kind⟩ := GeometryLimitClassification.classify W
    (fun i => by simpa [GeometryLimitClassification.dot,sq] using hu i) ho
  obtain ⟨τ,shape⟩ := classify_normalized (W := W ∘ σ)
    (fun i => hu (σ i)) (fun i j hij => ho _ _ (σ.injective.ne hij)) first orth kind
  exact ⟨τ.trans σ,shape⟩

#print axioms classify
end FiveShapes

