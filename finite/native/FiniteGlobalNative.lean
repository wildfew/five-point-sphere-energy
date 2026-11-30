import FiniteTreeNative
import FiniteGlobal

namespace FiveFiniteNative
open SphereFive FivePhysical FiveFiniteLocal FiniteCore

/-- Every admissible five-point configuration has at least the isolated energy. Equality
holds exactly for a permutation and an orientation-preserving rotation of the representative. -/
theorem classification {X : Config} (hX : onSphereDistinct X) :
    total V rootConfig ≤ total V X ∧
      (total V X = total V rootConfig ↔ RotationCongruent X rootConfig) :=
  FiveFiniteGlobal.classification_of_tree tree hX

#print axioms classification
end FiveFiniteNative
