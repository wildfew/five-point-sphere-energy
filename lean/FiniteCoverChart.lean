import FiniteCoverDomain
import FiniteCore

namespace FiniteCover
open SphereFive FiniteGeometry FiniteCore
noncomputable section

/-- In addition to containment of the physical point, keep both integer
endpoints inside the dyadic root domain along every edge of the split tree. -/
def RootSubBox (b : Box) : Prop :=
  b.size=4 ∧ ∀ i : Fin 4, rootBox[i.val]!.lo≤b[i.val]!.lo ∧
    b[i.val]!.lo≤b[i.val]!.hi ∧ b[i.val]!.hi≤rootBox[i.val]!.hi

theorem root_sub_self : RootSubBox rootBox := by
  refine ⟨rfl,?_⟩
  intro i
  fin_cases i <;> decide

theorem sub_split {b : Box} (hb : RootSubBox b) (a : Nat) (ha : a<4) :
    RootSubBox (split b a).1 ∧ RootSubBox (split b a).2 := by
  let mid := (b[a]!.lo+b[a]!.hi)/2
  let i : Fin 4 := ⟨a,ha⟩
  have ok := hb.2 i
  change rootBox[a]!.lo≤b[a]!.lo ∧ b[a]!.lo≤b[a]!.hi ∧ b[a]!.hi≤rootBox[a]!.hi at ok
  have midok : b[a]!.lo≤mid ∧ mid≤b[a]!.hi := by dsimp [mid]; omega
  have read {j : Fin 4} (v : Iv) :
      (b.set! a v)[j.val]! = if a=j.val then v else b[j.val]! := by
    have hj : j.val<b.size := by rw [hb.1];exact j.isLt
    simp only [Array.set!]
    rw [getElem!_pos _ _ (by simpa using hj), Array.getElem_setIfInBounds hj,getElem!_pos b j.val hj]
  constructor
  · refine ⟨by simpa [split,Array.set!] using hb.1,?_⟩
    intro j
    change rootBox[j.val]!.lo≤(b.set! a ⟨b[a]!.lo,mid⟩)[j.val]!.lo ∧ _
    simp only [split,read]
    by_cases h : a=j.val
    · subst a; simp_all [mid] <;> omega
    · simpa [h] using hb.2 j
  · refine ⟨by simpa [split,Array.set!] using hb.1,?_⟩
    intro j
    change rootBox[j.val]!.lo≤(b.set! a ⟨mid,b[a]!.hi⟩)[j.val]!.lo ∧ _
    simp only [split,read]
    by_cases h : a=j.val
    · subst a; simp_all [mid] <;> omega
    · simpa [h] using hb.2 j

def chartPoint {X : Config} (D : RootChart X) : Point := ![D.m,D.t,D.B,D.C]

theorem chart_in_root {X : Config} (D : RootChart X) : Contains rootBox (chartPoint D) := by
  refine ⟨rfl,?_⟩
  intro i
  fin_cases i
  · change decode 0 ≤ D.m ∧ D.m ≤ decode (ratUp 29 128)
    norm_num [decode,realScale,ratUp,ceilDiv,scale]
    exact ⟨D.mBound.1,D.mBound.2.le⟩
  · change decode 0 ≤ D.t ∧ D.t ≤ decode (ratUp 13 4)
    norm_num [decode,realScale,ratUp,ceilDiv,scale]
    exact ⟨D.tBound.1,D.tBound.2.le⟩
  · change decode (ratDown (-3) 16) ≤ D.B ∧ D.B ≤ decode (ratUp 7 8)
    norm_num [decode,realScale,ratUp,ratDown,ceilDiv,scale]
    exact ⟨by linarith only [D.BBound.1],D.BBound.2.le⟩
  · change decode (ratDown (-3) 16) ≤ D.C ∧ D.C ≤ decode (ratUp 7 8)
    norm_num [decode,realScale,ratUp,ratDown,ceilDiv,scale]
    exact ⟨by linarith only [D.CBound.1],D.CBound.2.le⟩

theorem chart_core {X : Config} {D : RootChart X} (h : Contains coreBox (chartPoint D)) :
    inCore D := by
  obtain ⟨_,hh⟩ := h
  have hu := hh 0; have ht := hh 1; have hb := hh 2; have hc := hh 3
  change decode (ratUp 16735 1000000)≤D.m ∧ D.m≤decode (ratDown 18737 1000000) at hu
  change decode (ratUp (-5) 1000)≤D.t ∧ D.t≤decode (ratDown 5 1000) at ht
  change decode (ratUp 1979297 10000000)≤D.B ∧ D.B≤decode (ratDown 2079298 10000000) at hb
  change decode (ratUp 1979297 10000000)≤D.C ∧ D.C≤decode (ratDown 2079298 10000000) at hc
  norm_num [decode,realScale,ratUp,ratDown,ceilDiv,scale] at hu ht hb hc
  rcases hu with ⟨u1,u2⟩; rcases ht with ⟨t1,t2⟩
  rcases hb with ⟨b1,b2⟩; rcases hc with ⟨c1,c2⟩
  refine ⟨⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

#print axioms chart_in_root
#print axioms chart_core
end
end FiniteCover
