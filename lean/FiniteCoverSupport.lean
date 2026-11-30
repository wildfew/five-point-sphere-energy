import FiniteCoverLeafGeometry
import FiniteCoverPotential
import FiniteGeometryTaylorSpec

namespace FiniteCover
open FiniteGeometryTaylor FiniteTransverse FiveRiesz
noncomputable section

theorem reference_lt (t : TaylorTerm) : reference t < scale :=
  (min_le_left ..).trans_lt (by decide : ratDown 35 1000 < scale)

theorem decode_reference_lt (t : TaylorTerm) : decode (reference t)<1 := by
  unfold decode
  apply (div_lt_one realScale_pos).mpr
  change ((reference t:Int):ℝ)<(scale:ℝ)
  exact_mod_cast reference_lt t

theorem decode_times_left (w n : Int) : decode (w*n)=(w:ℝ)*decode n := by
  unfold decode
  push_cast
  ring

theorem Iv.Encloses.timesPos {t : Iv} {x : ℝ} (h : t.Encloses x) {w : Int} (hw : 0≤w) :
    (t.times w).Encloses ((w:ℝ)*x) := by
  unfold Iv.times
  rw [if_pos hw]
  have hn : (0:ℝ)≤(w:ℝ) := by exact_mod_cast hw
  have eq (v : Int) : decode (v*w)=(w:ℝ)*decode v := by rw [mul_comm,decode_times_left]
  exact ⟨(eq _).le.trans (mul_le_mul_of_nonneg_left h.1 hn),
    (mul_le_mul_of_nonneg_left h.2 hn).trans (eq _).ge⟩

def rowValue (T : TaylorTerm) (v : ℝ) : ℝ := (T.wt:ℝ)*support (decode (reference T)) v

theorem natural_row {T : TaylorTerm} {v : ℝ} {I : Iv} (hw : 0≤T.wt)
    (hI : I.Encloses v) : decode (natSupport potential T I)≤rowValue T v := by
  let r := reference T
  let k := slope (decode r)
  obtain ⟨hf,hk,_⟩ := potential_sound (g:=r) (reference_lt T)
  have pos := (slope_pos (decode_reference_lt T)).le
  have hd := (hk.mul (enclose_exact (I.lo-r))).1
  rw [decode_sub] at hd
  have hmono := mul_le_mul_of_nonneg_left (sub_le_sub_right hI.1 (decode r)) pos
  unfold natSupport rowValue
  rw [decode_times_left,decode_add]
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hw)
  exact add_le_add hf.1 (hd.trans hmono)

theorem affine_row {T : TaylorTerm} {v c : ℝ} {d : Nat → ℝ} {anchor : Bool}
    (hw : 0≤T.wt) (H : ValidTerm T anchor v c d) :
    decode (affineSupport potential T anchor) +
      (T.wt:ℝ)*slope (decode (reference T))*linearPart H.grad d ≤ rowValue T v := by
  let r := reference T
  let p := potential r
  have hw' : (0:ℝ)≤(T.wt:ℝ) := by exact_mod_cast hw
  obtain ⟨hf,hk,_⟩ := potential_sound (g:=r) (reference_lt T)
  have hkpos := (slope_pos (decode_reference_lt T)).le
  have hd := (hk.mul (H.centerEnclosed.sub (enclose_exact r))).1
  have ht : 0≤decode T.err := (abs_nonneg _).trans H.residual
  have hr : -decode T.err≤v-c-linearPart H.grad d := (abs_le.mp H.residual).1
  have mulerr := (mul_le_mul_of_nonneg_right hk.2 ht).trans (up_valid p.slope.hi T.err)
  unfold affineSupport rowValue
  rw [decode_times_left]
  rw [show (T.wt:ℝ)*slope (decode (reference T))*linearPart H.grad d =
    (T.wt:ℝ)*(slope (decode r)*linearPart H.grad d) by ring,←mul_add]
  apply mul_le_mul_of_nonneg_left _ hw'
  rw [decode_sub,decode_add]
  change _≤mixture (decode r)+slope (decode r)*(v-decode r)
  cases anchor with
  | false =>
    simp only [Bool.false_eq_true,if_false]
    have hp := mul_le_mul_of_nonneg_left hr hkpos
    dsimp only [p] at mulerr
    linarith only [hf.1,hd,hp,mulerr]
  | true =>
    simp only [if_true,decode_zero,sub_zero]
    have hp := mul_nonneg hkpos (H.anchorLower rfl)
    linarith only [hf.1,hd,hp]

def realColumn (j : Nat) : List (Nat×ℝ) → ℝ
  | [] => 0
  | (n,x)::xs => (if n=j then x else 0)+realColumn j xs

theorem column_valid {g : List (Nat×Iv)} {f : List (Nat×ℝ)}
    (h : List.Forall₂ (fun (a : Nat×Iv) (b : Nat×ℝ) => a.1=b.1 ∧ a.2.Encloses b.2) g f)
    {k : Iv} {s : ℝ} (hk : k.Encloses s) {w : Int} (hw : 0≤w) (j : Nat) :
    (gradColumn k w j g).Encloses ((w:ℝ)*s*realColumn j f) := by
  induction h with
  | nil =>
    simpa [gradColumn,realColumn,decode_zero] using (enclose_exact 0)
  | @cons a b as bs h hs ih =>
    obtain ⟨a,x⟩ := a
    obtain ⟨b,y⟩ := b
    obtain ⟨hab,hxy⟩ := h
    change a=b at hab
    subst b
    by_cases he : a=j
    · simp only [gradColumn,realColumn,if_pos he]
      convert ((hk.mul hxy).timesPos hw).add ih using 1 <;> ring
    · simpa [gradColumn,realColumn,he] using ih

theorem linear_columns {g : List (Nat×ℝ)} {d : Nat→ℝ} (hd : ∀ j≥4,d j=0) :
    linearPart g d = realColumn 0 g*d 0+realColumn 1 g*d 1+
      realColumn 2 g*d 2+realColumn 3 g*d 3 := by
  induction g with
  | nil => simp [linearPart,realColumn]
  | cons p g ih =>
    obtain ⟨n,x⟩ := p
    change x*d n + linearPart g d = _
    rw [ih]
    by_cases hn : n<4
    · have h : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
      rcases h with rfl|rfl|rfl|rfl <;> simp [realColumn] <;> ring
    · have n0 : n≠0 := by omega
      have n1 : n≠1 := by omega
      have n2 : n≠2 := by omega
      have n3 : n≠3 := by omega
      simp [realColumn,n0,n1,n2,n3,hd n (by omega)]

end
end FiniteCover
#print axioms FiniteCover.natural_row
#print axioms FiniteCover.affine_row

