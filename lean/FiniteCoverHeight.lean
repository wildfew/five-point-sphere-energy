import FiniteCoverHeightScale

noncomputable section
namespace FiniteCover

private theorem scaledOff {k : Iv} {v : ℝ} {m n : Int} (hk : k.Encloses v)
    (hn : 0≤k.lo) (hm : 0≤m) (hp : 0≤n) :
    ((k.divNat 2).mul ((exactI m).mul (exactI n))).Encloses ((v/2)*(decode m*decode n)) ∧
    0≤((k.divNat 2).mul ((exactI m).mul (exactI n))).lo := by
  have hv : (k.divNat 2).Encloses (v/2) := hk.divNat (by decide : 0<2)
  have hmn := (enclose_exact m).mul (enclose_exact n)
  have hpq : 0≤((exactI m).mul (exactI n)).lo :=
    height_interval_nonneg (enclose_exact m) (enclose_exact n) hm hp
  exact ⟨hv.mul hmn,height_interval_nonneg hv hmn (Int.ediv_nonneg hn (by decide)) hpq⟩

/-- The exact integer correction emitted by every exterior leaf bounds the
three coupled transverse coordinates simultaneously. The shift proposal is
arbitrary: the final minor test alone validates a nonnegative shift. -/
theorem heightCorrection_sound {d e f : Int} {ka kb kc : Iv} {mx my mz : Int}
    {A B C x y z : ℝ} (ha : ka.Encloses A) (hb : kb.Encloses B) (hc : kc.Encloses C)
    (h₁ : 0≤ka.lo) (h₂ : 0≤kb.lo) (h₃ : 0≤kc.lo)
    (hx : |x|≤decode mx) (hy : |y|≤decode my) (hz : |z|≤decode mz) :
    decode (heightCorrection d e f ka kb kc mx my mz) ≤
      decode d*x^2+decode e*y^2+decode f*z^2+A*x*y+B*x*z+C*y*z := by
  have ha' : (ka.divNat 2).Encloses (A/2) := ha.divNat (by decide : 0<2)
  have hb' : (kb.divNat 2).Encloses (B/2) := hb.divNat (by decide : 0<2)
  have hc' : (kc.divNat 2).Encloses (C/2) := hc.divNat (by decide : 0<2)
  have hx' := decode_nonneg_iff.mp ((abs_nonneg x).trans hx)
  have hy' := decode_nonneg_iff.mp ((abs_nonneg y).trans hy)
  have hz' := decode_nonneg_iff.mp ((abs_nonneg z).trans hz)
  by_cases first : minor d e f (ka.divNat 2) (kb.divNat 2) (kc.divNat 2)=true
  · rw [heightCorrection,if_pos first,height_decode_zero]
    have pass := (minor_sound ha' hb' hc' (Int.ediv_nonneg h₁ (by decide))
      (Int.ediv_nonneg h₂ (by decide)) (Int.ediv_nonneg h₃ (by decide)) first x y z).1
    unfold quadratic at pass
    linarith only [pass]
  let D := d*mx*mx/(scale*scale)
  let E := e*my*my/(scale*scale)
  let F := f*mz*mz/(scale*scale)
  let a := (ka.divNat 2).mul ((exactI mx).mul (exactI my))
  let b := (kb.divNat 2).mul ((exactI mx).mul (exactI mz))
  let c := (kc.divNat 2).mul ((exactI my).mul (exactI mz))
  let r := heightHint D E F a b c
  let fb := min 0 D+min 0 E+min 0 F-2*(a.hi+b.hi+c.hi)
  have ⟨ar,ap⟩ := scaledOff ha h₁ hx' hy'
  have ⟨br,bp⟩ := scaledOff hb h₂ hx' hz'
  have ⟨cr,cp⟩ := scaledOff hc h₃ hy' hz'
  obtain ⟨X,hX,ex⟩ := height_normalize hx
  obtain ⟨Y,hY,ey⟩ := height_normalize hy
  obtain ⟨Z,hZ,ez⟩ := height_normalize hz
  let Q := quadratic (decode D) (decode E) (decode F) ((A/2)*(decode mx*decode my))
    ((B/2)*(decode mx*decode mz)) ((C/2)*(decode my*decode mz)) X Y Z
  have corr : decode (heightCorrection d e f ka kb kc mx my mz) ≤ Q := by
    rw [heightCorrection,if_neg first]
    change decode (if (decide (0≤r) && minor (D+r) (E+r) (F+r) a b c) then max fb (-3*r) else fb) ≤ Q
    have fallback : decode fb≤Q := height_fallback ar br cr ap bp cp hX hY hZ
    split
    next h =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      have ht : decode (-3*r)≤Q := height_shift ar br cr h.1 ap bp cp hX hY hZ h.2
      rcases le_total fb (-3*r) with h|h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
    next => exact fallback
  apply corr.trans
  rw [ex,ey,ez]
  dsimp only [Q,quadratic,D,E,F]
  linarith only [
    mul_le_mul_of_nonneg_right (height_diag_floor d mx) (sq_nonneg X),
    mul_le_mul_of_nonneg_right (height_diag_floor e my) (sq_nonneg Y),
    mul_le_mul_of_nonneg_right (height_diag_floor f mz) (sq_nonneg Z)]

#print axioms heightCorrection_sound
end FiniteCover
