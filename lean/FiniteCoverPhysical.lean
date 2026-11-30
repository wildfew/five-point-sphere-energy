import FiniteCoverFace
import FiniteCoverInteractionLeaf
import FiniteCoverActualData
import FiniteGeometryTaylor

namespace FiniteCover
open SphereFive FiniteGeometry FiniteGeometryTaylor
noncomputable section

set_option maxHeartbeats 1800000

private theorem height_cap (m : Array Int) (hf : Int) (j : Fin 3) :
    (heightMaxima m hf)[j.val]!≤scale := by
  have h (a : Int) : min zMax a≤scale := (min_le_left _ _).trans (by decide : zMax≤scale)
  fin_cases j <;> exact h _

private theorem weight_nonneg (b : Box) (i : Fin 7) :
    0≤(taylorData b).1[i.val]!.wt := by
  rw [actual_weights]
  fin_cases i <;> decide

/-- Every accepted exterior leaf bounds the true ten-pair energy in the root chart. -/
theorem physical_exterior {X : Config} (D : RootChart X) (hX : onSphereDistinct X)
    {b : Box} (hb : RootSubBox b) (hx : Contains b (chartPoint D)) (he : exterior b=true) :
    (8037909621/1000000000 : ℝ)<FivePhysical.total FivePhysical.V X := by
  let terms := (taylorData b).1
  let widths := (taylorData b).2
  let I := terms.map (fun r => domainIv r widths)
  let um := b[0]!.hi
  let hf := iSqrt (scale*scale-um*um) (2^68)
  let mt := poleMins I
  let z := heightMaxima mt hf
  let far := 2*down b[0]!.lo b[0]!.lo-scale
  let base := supportBase potential terms widths I
  let extra := heightPart potential um I mt z (terms.map (slopeData potential))
  change (if hf≤0 then false else if cap<mt[0]! || cap<mt[1]! || cap<mt[2]! then true
    else if faceCut I z far 0 || faceCut I z far 1 || faceCut I z far 2 then true
    else if base≤threshold then false else decide (threshold<base+extra))=true at he
  by_cases hfneg : hf≤0
  · simp [hfneg] at he
  rw [if_neg hfneg] at he
  have hpos : 0<hf := lt_of_not_ge hfneg
  obtain ⟨hm,ha⟩ := midpoint_conditions b hb.2
  have valid (i : Fin 7) : ValidTerm terms[i.val]! (i.val==0)
      (correlator (coordinate (chartPoint D)) i.val)
      (correlator (midpointReal b) i.val) (offset b (chartPoint D)) :=
    taylorData_valid b (chartPoint D) hx hm ha i
  have bounds := mapped_intervals hx valid (actual_correlator_range D)
  have ru := hb.2 0
  have u0 : 0≤b[0]!.lo := ru.1
  have u01 : b[0]!.lo ≤ um := ru.2.1
  have u1 : um≤scale := ru.2.2.trans (by decide)
  have uwithin : decode b[0]!.lo ≤ D.m ∧ D.m ≤ decode um := hx.2 0
  have hhf : decode hf≤D.h := pole_normal_floor D.mBound.1 (by linarith only [D.hBound])
    uwithin.2 (u0.trans u01) u1 D.norm
  have rows := pole_data_rows D I hpos hhf bounds
  have zs (j : Fin 3) : 0≤z[j.val]! ∧ z[j.val]!≤scale := by
    constructor
    · exact decode_nonneg_iff.mp ((abs_nonneg _).trans (rows j).2.2)
    · exact height_cap mt hf j
  have fcut := face_cuts_false D I z b[0]!.lo (decode_nonneg u0) uwithin.1 bounds
    (fun j => (rows j).2.2) zs
  have n0 : ¬cap<mt[0]! := not_lt.mpr (rows 0).1
  have n1 : ¬cap<mt[1]! := not_lt.mpr (rows 1).1
  have n2 : ¬cap<mt[2]! := not_lt.mpr (rows 2).1
  simp only [decide_eq_false n0,decide_eq_false n1,decide_eq_false n2,
    Bool.false_or,Bool.false_eq_true,if_false] at he
  change (faceCut I z far 0 || faceCut I z far 1 || faceCut I z far 2)=false at fcut
  rw [fcut] at he
  simp only [Bool.false_eq_true,if_false] at he
  split at he
  · exact Bool.noConfusion he
  have strict : threshold < base+extra := of_decide_eq_true he
  have basele := support_base_sound valid (weight_nonneg b) bounds
    (fun j => offset_bound hx j.val) (fun _ hj => offset_zero hx.1 hj)
  have energy := interaction_total D hX terms I mt z um (actual_size b)
    (actual_weights b) uwithin.2 bounds
    (fun j => ⟨(rows j).1.trans_lt (by decide : cap<scale),(rows j).2.1⟩)
    (fun j => (rows j).2.2)
  change decode base ≤ _ at basele
  change (∑ i : Fin 7, rowValue terms[i.val]! (correlator (coordinate (chartPoint D)) i.val))
    +decode extra ≤ _ at energy
  have decoded : decode threshold<decode (base+extra) :=
    div_lt_div_of_pos_right (by exact_mod_cast strict) realScale_pos
  have cutoff : (8037909621/1000000000:ℝ)≤decode threshold := by
    norm_num [threshold,ratUp,ceilDiv,decode,realScale,scale]
  rw [decode_add] at decoded
  exact ((cutoff.trans_lt decoded).trans_le (add_le_add_right basele _)).trans_le energy

end
end FiniteCover
#print axioms FiniteCover.physical_exterior

