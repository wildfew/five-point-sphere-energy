import FiniteCoverPhysical
import FiniteGlobalAssembly

namespace FiveFiniteGlobal
open SphereFive FivePhysical FiveFiniteLocal FiniteCore FiniteCover

/-- For the stated potential every exterior box accepted by the executable predicate
has physical energy strictly above the admissible trial cutoff. -/
theorem exterior_sound : ExteriorSound :=
  fun hX D _ hb hx he => physical_exterior D hX hb hx he

/-- A certificate covering the specified root box closes both the energy bound
and the equality case for every five distinct points on the unit sphere. -/
theorem classification_of_tree (h : Cover exterior rootBox) {X : Config}
    (hX : onSphereDistinct X) :
    total V rootConfig ≤ total V X ∧
      (total V X = total V rootConfig ↔ RotationCongruent X rootConfig) :=
  classification_of_cover h exterior_sound hX

#print axioms exterior_sound
#print axioms classification_of_tree
end FiveFiniteGlobal
