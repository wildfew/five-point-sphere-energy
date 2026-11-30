import FiniteCoverSupport

namespace FiniteCover
open FiniteGeometryTaylor FiniteTransverse FiveRiesz
noncomputable section

private theorem decode_add7 (f : Nat→Int) : decode (add7 f) = ∑ i : Fin 7, decode (f i.val) := by
  simp [add7,Fin.sum_univ_succ]
  ring

private theorem encloses_iv7 {f : Nat→Iv} {s : Fin 7→ℝ} (h : ∀ i : Fin 7, (f i.val).Encloses (s i)) :
    (iv7 f).Encloses (∑ i : Fin 7, s i) := by
  have ht := ((((((h 0).add (h 1)).add (h 2)).add (h 3)).add (h 4)).add (h 5)).add (h 6)
  convert ht using 1
  simp [Fin.sum_univ_succ]
  ring

theorem weighted_lower {I : Iv} {v a : ℝ} {w : Int}
    (hv : I.Encloses v) (ha : |a|≤decode w) : -decode (up I.mag w)≤v*a := by
  have hab : |v|≤decode I.mag := by
    apply abs_le.mpr
    constructor
    · have he := decode_mono (le_max_left (-I.lo) I.hi)
      rw [decode_neg] at he
      change -decode (max (-I.lo) I.hi) ≤ v
      linarith only [he,hv.1]
    · exact hv.2.trans (decode_mono (le_max_right ..))
  have ht := mul_le_mul hab ha (abs_nonneg _) ((abs_nonneg _).trans hab)
  rw [← abs_mul] at ht
  exact (abs_le.mp (ht.trans (up_valid _ _))).1

/-- The bit-level natural and Taylor supports both bound the true seven-term sum.
The four linear coefficients are added before taking absolute values. -/
theorem support_base_sound {ts : Array TaylorTerm} {ws : Array Int} {ivs : Array Iv}
    {v c : Fin 7 → ℝ} {d : Nat→ℝ}
    (hv : ∀ i : Fin 7, ValidTerm ts[i.val]! (i.val==0) (v i) (c i) d)
    (hw : ∀ i : Fin 7, 0≤ts[i.val]!.wt)
    (hivs : ∀ i : Fin 7, ivs[i.val]!.Encloses (v i))
    (hoff : ∀ j : Fin 4, |d j.val|≤decode ws[j.val]!)
    (hd0 : ∀ j≥4,d j=0) :
    decode (supportBase potential ts ws ivs) ≤ ∑ i : Fin 7, rowValue ts[i.val]! (v i) := by
  let T (i : Fin 7) := ts[i.val]!
  let k (i : Fin 7) := slope (decode (reference (T i)))
  let w (i : Fin 7) := ((T i).wt:ℝ)
  let F (i : Fin 7) (j : Nat) := w i*k i*realColumn j (hv i).grad
  let C (j : Nat) := iv7 (fun i =>
    let t := ts[i]!
    gradColumn (slopeData potential t) t.wt j t.grad)
  let pen (j : Nat) := up (C j).mag ws[j]!
  let lin (i : Fin 7) := w i*k i*linearPart (hv i).grad d
  let a := add7 fun i => affineSupport potential ts[i]! (i==0)
  let n := add7 fun i => natSupport potential ts[i]! ivs[i]!
  have hnat : decode n≤∑ i : Fin 7, rowValue (T i) (v i) := by
    rw [show decode n=∑ i : Fin 7, decode (natSupport potential (T i) ivs[i.val]!) from decode_add7 _]
    exact Finset.sum_le_sum (fun i _ => natural_row (hw i) (hivs i))
  have hpol : decode a + ∑ i : Fin 7, lin i ≤ ∑ i : Fin 7, rowValue (T i) (v i) := by
    rw [show decode a=∑ i : Fin 7, decode (affineSupport potential (T i) (i.val==0)) from decode_add7 _,
      ←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => affine_row (hw i) (hv i))
  have hC (j : Nat) : (C j).Encloses (∑ i : Fin 7, F i j) := by
    apply encloses_iv7
    intro i
    exact column_valid (hv i).gradEnclosed (potential_sound (reference_lt _)).2.1 (hw i) j
  have hp (j : Fin 4) : -decode (pen j.val) ≤ (∑ i : Fin 7, F i j.val)*d j.val :=
    weighted_lower (hC j.val) (hoff j)
  have hp' := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j)
  have hsum : (∑ j : Fin 4,(∑ i : Fin 7,F i j.val)*d j.val)=∑ i : Fin 7,lin i := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [lin,F]
    rw [linear_columns hd0]
    simp [Fin.sum_univ_succ]
    ring
  rw [hsum] at hp'
  have hsumlow : -decode (pen 0)-decode (pen 1)-decode (pen 2)-decode (pen 3)≤∑ i : Fin 7,lin i := by
    convert hp' using 1
    simp [Fin.sum_univ_succ]
    ring
  change decode (max (a-pen 0-pen 1-pen 2-pen 3) n) ≤ _
  rcases le_total (a-pen 0-pen 1-pen 2-pen 3) n with h|h
  · rw [max_eq_right h]
    exact hnat
  · rw [max_eq_left h]
    simp only [decode_sub]
    linarith only [hsumlow,hpol]

end
end FiniteCover

#print axioms FiniteCover.support_base_sound

