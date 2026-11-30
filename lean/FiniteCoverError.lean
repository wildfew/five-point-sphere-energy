import FiniteCoverSupportSum

namespace FiniteCover
open FiniteGeometryTaylor
noncomputable section

theorem decode_max (a b : Int) : decode (max a b)=max (decode a) (decode b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right (decode_mono h)]
  · rw [max_eq_left h,max_eq_left (decode_mono h)]

theorem decode_min (a b : Int) : decode (min a b)=min (decode a) (decode b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (decode_mono h)]
  · rw [min_eq_right h,min_eq_right (decode_mono h)]

private theorem abs_coeff {I : Iv} {s : ℝ} (h : I.Encloses s) : |s|≤decode I.mag := by
  unfold Iv.mag
  rw [decode_max,decode_neg]
  apply abs_le.mpr
  exact ⟨by linarith only [h.1,le_max_left (-decode I.lo) (decode I.hi)],
    h.2.trans (le_max_right ..)⟩

private theorem linear_budget {q : List (Nat×Iv)} {g : List (Nat×ℝ)}
    (hh : List.Forall₂ (fun (a : Nat×Iv) (b : Nat×ℝ) => a.1=b.1 ∧ a.2.Encloses b.2) q g)
    {d : Nat→ℝ} {ws : Array Int} (hw : ∀ j, |d j|≤decode ws[j]!) (acc : Int) :
    |linearPart g d|+decode acc≤
      decode (q.foldl (fun a jt => a+up jt.2.mag ws[jt.1]!) acc) := by
  induction hh generalizing acc with
  | nil => simp [linearPart]
  | @cons a b as bs h _ ih =>
    obtain ⟨i,v⟩ := a
    obtain ⟨j,s⟩ := b
    obtain ⟨hij,hs⟩ := h
    change i=j at hij
    subst j
    change |s*d i+linearPart bs d|+decode acc≤_
    rw [List.foldl_cons]
    have hterm := mul_le_mul (abs_coeff hs) (hw i) (abs_nonneg _)
      ((abs_nonneg _).trans (abs_coeff hs))
    rw [← abs_mul] at hterm
    have hb := hterm.trans (up_valid _ _)
    have he := ih (acc+up v.mag ws[i]!)
    rw [decode_add] at he
    exact (add_le_add_right (abs_add_le _ _) _).trans (by linarith)

theorem domainIv_sound {T : TaylorTerm} {anchor : Bool} {v c : ℝ} {d : Nat→ℝ}
    (H : ValidTerm T anchor v c d) {ws : Array Int} (hw : ∀ j, |d j|≤decode ws[j]!)
    (hv : |v|≤1) : (domainIv T ws).Encloses v := by
  let e := T.grad.foldl (fun a jt => a+up jt.2.mag ws[jt.1]!) T.err
  have hb := linear_budget H.gradEnclosed hw T.err
  change |linearPart H.grad d|+decode T.err≤decode e at hb
  have ht := abs_add_le (v-c-linearPart H.grad d) (linearPart H.grad d)
  rw [sub_add_cancel] at ht
  have he : |v-c|≤decode e := by linarith only [hb,ht,H.residual]
  change decode (max (-scale) (T.center.lo-e))≤v ∧ v≤decode (min scale (T.center.hi+e))
  rw [decode_max,decode_min,decode_neg,decode_one,decode_add,decode_sub]
  exact ⟨max_le (abs_le.mp hv).1 (by linarith only [(abs_le.mp he).1,H.centerEnclosed.1]),
    le_min (abs_le.mp hv).2 (by linarith only [(abs_le.mp he).2,H.centerEnclosed.2])⟩

end
end FiniteCover
#print axioms FiniteCover.domainIv_sound

