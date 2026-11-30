import FiniteGeometryTaylorRounding

namespace FiniteGeometryTaylor
open FiniteCover
noncomputable section

/-- Integer endpoints confined to the replay root suffice for both analytic
midpoint hypotheses of the seven-term Taylor expansion. -/
theorem midpoint_conditions (b : Box) (hb : ∀ i : Fin 4,
    rootBox[i.val]!.lo≤b[i.val]!.lo ∧ b[i.val]!.lo≤b[i.val]!.hi ∧ b[i.val]!.hi≤rootBox[i.val]!.hi) :
    0≤midpointReal b 0 ∧ ∀ j : Fin 3, |midpointReal b (j.val+1)|≤4 := by
  have h (i : Fin 4) :
      decode (rootBox[i.val]!.lo) ≤ midpointReal b i.val ∧
      midpointReal b i.val ≤ decode (rootBox[i.val]!.hi) := by
    have hi := hb i
    constructor <;> apply decode_mono <;> dsimp only [midpointInt] <;> omega
  have hroot : decode (rootBox[0]!.lo)=0 := by norm_num [rootBox,decode]
  have ha (j : Fin 3) : -4≤decode (rootBox[j.val+1]!.lo) ∧ decode (rootBox[j.val+1]!.hi)≤4 := by
    fin_cases j <;> norm_num [rootBox,decode,ratDown,ratUp,ceilDiv,realScale,scale]
  refine ⟨?_,?_⟩
  · have hz := (h 0).1
    change decode (rootBox[0]!.lo)≤midpointReal b 0 at hz
    rwa [hroot] at hz
  · intro j
    obtain ⟨lo,hi⟩ := h j.succ
    exact abs_le.mpr ⟨(ha j).1.trans lo,hi.trans (ha j).2⟩

#print axioms midpoint_conditions
end
end FiniteGeometryTaylor

