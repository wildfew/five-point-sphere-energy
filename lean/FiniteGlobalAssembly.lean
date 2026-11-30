import FiniteCoverChart
import FiniteRotation

namespace FiveFiniteGlobal
open SphereFive FivePhysical FiveFiniteLocal FiniteGeometry FiniteCore FiniteCover
noncomputable section

/-- Real semantic obligation for an exterior leaf of the subdivision.
The two integer endpoints of every coordinate stay within the root box. -/
def ExteriorSound := ∀ {X : Config}, onSphereDistinct X →
    ∀ (D : RootChart X) (b : Box), RootSubBox b → Contains b (chartPoint D) →
      exterior b=true → 8037909621/1000000000 < FivePhysical.total V X

/-- Assembly from the integer proof tree and the real semantics of its leaf test. -/
theorem classification_of_cover (tree : Cover exterior rootBox) (sound : ExteriorSound)
    {X : Config} (hv : onSphereDistinct X) :
    total V rootConfig≤total V X ∧ (total V X=total V rootConfig ↔ RotationCongruent X rootConfig) := by
  have upper : total V rootConfig<8037909621/1000000000 :=
    root_below_cutoff.trans (by norm_num)
  by_cases low : total V X≤8037909621/1000000000
  · obtain ⟨D⟩ := rootChart_of_energy hv low
    have core : inCore D := by
      rcases tree.sound_with (I:=RootSubBox) (fun b a ha hb=>sub_split (b:=b) hb a ha) root_sub_self (chart_in_root D) with inc|out
      · exact chart_core inc
      · rcases out with ⟨b,checked,mem,valid⟩
        exact False.elim ((not_lt_of_ge low) (sound hv D b valid mem checked))
    exact ⟨(physical_core hv D core).1,fun h=>rotation_of_gram (core_congruent hv D core h),
           energy_of_rotation hv rootConfig_value.1⟩
  · have strict := upper.trans (lt_of_not_ge low)
    exact ⟨strict.le,fun h=>False.elim (strict.ne' h),energy_of_rotation hv rootConfig_value.1⟩

#print axioms classification_of_cover
end
end FiveFiniteGlobal
