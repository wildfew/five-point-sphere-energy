import FiniteCoverTree
import FiniteCoverBounds

namespace FiniteCover
noncomputable section

abbrev Point := Fin 4 → ℝ
def Contains (b : Box) (x : Point) : Prop :=
  b.size=4 ∧ ∀ i : Fin 4, b[i.val]!.Encloses (x i)

private theorem read_set {b : Box} {i j : Nat} {v : Iv} (hj : j<b.size) :
    (b.set! i v)[j]! = if i=j then v else b[j]! := by
  simp only [Array.set!]
  rw [getElem!_pos _ j (by simpa using hj),Array.getElem_setIfInBounds hj,getElem!_pos b j hj]

theorem contains_split {b : Box} {x : Point} (hx : Contains b x) (axis : Nat) (ha : axis<4) :
    Contains (split b axis).1 x ∨ Contains (split b axis).2 x := by
  let i : Fin 4 := ⟨axis,ha⟩
  let mid := ((b[axis]!).lo+(b[axis]!).hi)/2
  by_cases h : x i ≤ decode mid
  · left
    refine ⟨by simpa [split,Array.set!] using hx.1,?_⟩
    intro j
    change (b.set! axis ⟨(b[axis]!).lo,mid⟩)[j.val]!.Encloses _
    rw [read_set (by rw [hx.1]; exact j.isLt)]
    by_cases e : axis=j.val
    · rw [if_pos e]
      have hij : i=j := Fin.ext e
      subst j
      exact ⟨(hx.2 i).1,h⟩
    · rw [if_neg e]; exact hx.2 j
  · right
    refine ⟨by simpa [split,Array.set!] using hx.1,?_⟩
    intro j
    change (b.set! axis ⟨mid,(b[axis]!).hi⟩)[j.val]!.Encloses _
    rw [read_set (by rw [hx.1]; exact j.isLt)]
    by_cases e : axis=j.val
    · rw [if_pos e]
      have hij : i=j := Fin.ext e
      subst j
      exact ⟨(le_of_not_ge h),(hx.2 i).2⟩
    · rw [if_neg e]; exact hx.2 j

theorem inside_sound {b : Box} {x : Point} (h : inside b coreBox = true) (hx : Contains b x) :
    Contains coreBox x := by
  refine ⟨rfl,?_⟩
  intro j
  have e := (List.all_eq_true.mp h) j.val (List.mem_range.mpr j.isLt)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at e
  exact ⟨(decode_mono e.1.1).trans (hx.2 j).1, (hx.2 j).2.trans (decode_mono e.2)⟩

/-- A predicate holds at every real point of the box on a verified branch. -/
def Safe (test : Box → Bool) (x : Point) : Prop :=
  Contains coreBox x ∨ ∃ b : Box, test b = true ∧ Contains b x

private theorem walk_points_with {I : Box → Prop}
    (hered : ∀ b a, a<4 → I b → I (split b a).1 ∧ I (split b a).2)
    {code : List Char} {work : List Box} {test : Box → Bool} {x : Point}
    (verified : walkWith test work code = true) (hit : ∃ b ∈ work, Contains b x ∧ I b) :
    Contains coreBox x ∨ ∃ b : Box, test b=true ∧ Contains b x ∧ I b := by
  induction code generalizing work with
  | nil =>
    simp [walkWith] at verified
    simp [verified] at hit
  | cons c rs ih =>
    rcases work with _ | ⟨b,rest⟩
    · simp [walkWith] at verified
    simp only [walkWith] at verified
    rcases hit with ⟨z,hz,hx,hI⟩
    by_cases hep : c=='P'
    · rw [if_pos hep,Bool.and_eq_true] at verified
      rcases List.mem_cons.mp hz with h|h
      · subst z; exact Or.inr ⟨b,verified.1,hx,hI⟩
      · exact ih verified.2 ⟨z,h,hx,hI⟩
    by_cases hel : c=='L'
    · rw [if_neg hep,if_pos hel,Bool.and_eq_true] at verified
      rcases List.mem_cons.mp hz with h|h
      · subst z; exact Or.inl (inside_sound verified.1 hx)
      · exact ih verified.2 ⟨z,h,hx,hI⟩
    rw [if_neg hep,if_neg hel] at verified
    split at verified
    next hc =>
      have : c.toNat-'0'.toNat<4 := by
        simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
        have hl : 48≤c.toNat := hc.1
        have hu : c.toNat≤51 := hc.2
        change c.toNat-48<4
        omega
      apply ih verified
      rcases List.mem_cons.mp hz with h|h
      · subst z
        rcases contains_split hx _ this with h'|h'
        · exact ⟨_,by simp,h',(hered _ _ this hI).1⟩
        · exact ⟨_,by simp,h',(hered _ _ this hI).2⟩
      · exact ⟨_,by simp [h],hx,hI⟩
    next => contradiction

theorem verified_points {b : Box} {code : String} {test : Box → Bool}
    (h : walkWith test [b] code.toList = true) {x : Point} (hx : Contains b x) : Safe test x := by
  simpa [Safe] using walk_points_with (I:=fun _ => True) (by simp) h ⟨b,by simp,hx,trivial⟩

theorem Cover.sound {test : Box → Bool} {b : Box} (hc : Cover test b)
    {x : Point} (hx : Contains b x) : Safe test x := by
  induction hc with
  | packed h => exact verified_points h hx
  | fork i hi _ _ il ir => exact (contains_split hx i hi).elim il ir

theorem Cover.sound_with {I : Box → Prop}
    (hered : ∀ b a, a<4 → I b → I (split b a).1 ∧ I (split b a).2)
    {test : Box → Bool} {b : Box} (hc : Cover test b) (hi : I b)
    {x : Point} (hx : Contains b x) :
    Contains coreBox x ∨ ∃ b : Box, test b=true ∧ Contains b x ∧ I b := by
  induction hc with
  | packed h => exact walk_points_with hered h ⟨_,by simp,hx,hi⟩
  | fork i ha _ _ il ir =>
    rcases hered _ i ha hi with ⟨hl,hr⟩
    rcases contains_split hx i ha with hx|hx
    · exact il hl hx
    · exact ir hr hx

end
end FiniteCover

