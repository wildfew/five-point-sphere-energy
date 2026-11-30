import FiniteCoverReplay
import FiniteCoverBounds
import Mathlib.Tactic.FieldSimp

namespace FiniteCover

noncomputable section

theorem decode_one : decode scale=1 := by norm_num [decode,realScale,scale]
theorem decode_zero : decode 0=0 := by simp [decode]
theorem decode_nonneg {n : Int} (h : 0≤n) : 0≤decode n :=
  decode_zero ▸ decode_mono h

theorem decode_pos {n : Int} (h : 0<n) : 0<decode n :=
  div_pos (by exact_mod_cast h) realScale_pos

theorem divided_upper {n m : Int} (hm : 0<m) :
    decode n/decode m ≤ decode (ceilDiv (n*scale) m) := by
  have he := div_le_div_of_nonneg_right (ceil_real (n*scale) m hm) realScale_pos.le
  apply le_trans _ he
  unfold decode realScale
  push_cast
  have h₁ : ((scale:Int):ℝ)≠0 := by norm_num [scale]
  have h₂ : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  field_simp <;> rfl

theorem iSqrt_bounds {n : Int} (hn : 0≤n) (g : Nat) :
    0≤iSqrt n g ∧ iSqrt n g*iSqrt n g≤n := by
  unfold iSqrt
  dsimp only
  split <;> rename_i h
  · exact ⟨Int.ofNat_nonneg _,h⟩
  · simpa using hn

theorem pole_normal_floor {u h : ℝ} {a : Int} (hu : 0≤u) (hh : 0≤h)
    (hu' : u≤decode a) (ha : 0≤a) (ha' : a≤scale) (norm : u^2+h^2=1) :
    decode (iSqrt (scale*scale-a*a) (2^68)) ≤ h := by
  have hn : 0≤scale*scale-a*a := by
    have := mul_le_mul ha' ha' ha (by decide : (0:Int)≤scale)
    omega
  obtain ⟨_,hs⟩ := iSqrt_bounds hn (2^68)
  let f := iSqrt (scale*scale-a*a) (2^68)
  have hsq : decode f ^2 + decode a^2 ≤ 1 := by
    have hreal : (f:ℝ)*(f:ℝ)≤(scale:ℝ)*(scale:ℝ)-(a:ℝ)*(a:ℝ) := by exact_mod_cast hs
    have hn := realScale_pos
    unfold decode
    change ((f:ℝ)/realScale)^2+((a:ℝ)/realScale)^2≤1
    rw [div_pow,div_pow,← add_div]
    apply (div_le_iff₀ (sq_pos_of_pos hn)).2
    change _ ≤ 1*(scale:ℝ)^2
    nlinarith only [hreal]
  have uu := mul_le_mul hu' hu' hu (hu.trans hu')
  nlinarith only [hsq,norm,uu,hh,sq_nonneg (decode f-h)]

/-- The encoded lower endpoint for q*s works for either sign of s. -/
theorem midpoint_lower {q s : ℝ} {ell q0 : Int} (hq : decode q0≤q) (h0q : 0≤q)
    (hq1 : q≤1) (hs : decode ell≤s) :
    decode (min ell (down q0 ell)) ≤ q*s := by
  have lo := mul_le_mul_of_nonneg_left hs h0q
  apply le_trans _ lo
  by_cases h : 0≤decode ell
  · exact (decode_mono (min_le_right ..)).trans ((down_valid _ _).trans
      (mul_le_mul_of_nonneg_right hq h))
  · have hh := mul_le_mul_of_nonpos_right hq1 (le_of_not_ge h)
    exact (decode_mono (min_le_left ..)).trans (by simpa using hh)

/-- The two physical pole contacts give the sharper height cap used in each box. -/
theorem height_bound {q s h z : ℝ} {ell capI hf zlim : Int} (hfpos : 0<hf)
    (hl : decode ell ≤ q*s) (hh : decode hf≤h) (hp : q*s+h*z≤decode capI)
    (hm : q*s-h*z≤decode capI) (hz : |z|≤decode zlim) :
    |z|≤decode (min zlim (ceilDiv ((capI-ell)*scale) hf)) := by
  have hh' := mul_le_mul_of_nonneg_right hh (abs_nonneg z)
  have h' : decode hf*|z|≤decode capI-decode ell := by
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h] at hh' ⊢; linarith
    · rw [abs_of_nonpos h] at hh' ⊢; linarith
  have h'' : |z|≤decode (ceilDiv ((capI-ell)*scale) hf) := by
    apply le_trans _ (divided_upper hfpos)
    rw [decode_sub]
    apply (le_div_iff₀ (decode_pos hfpos)).2
    linarith only [h']
  rcases le_total zlim (ceilDiv ((capI-ell)*scale) hf) with ha|ha
  · rwa [min_eq_left ha]
  · rwa [min_eq_right ha]

/-- Certified far-pair cut at either side, after bounding q_i q_j below and |z_i z_j| above. -/
theorem face_bounds {s q z : ℝ} {lo hi q0 zcap : Int}
    (hl : decode lo≤s) (hh : s≤decode hi) (hq0 : 0≤q) (hq : decode q0≤q) (hq1 : q≤1)
    (hz : |z|≤decode zcap) :
    decode (min lo (down q0 lo)-zcap)≤q*s+z ∧
    q*s+z≤decode (max hi (up q0 hi)+zcap) := by
  have low := midpoint_lower hq hq0 hq1 hl
  have hmul := mul_le_mul_of_nonneg_left hh hq0
  have hh' : q*decode hi ≤ decode (max hi (up q0 hi)) := by
    rcases le_total 0 (decode hi) with h|h
    · have h₁ := mul_le_mul_of_nonneg_right hq1 h
      exact (by simpa using h₁ : q*decode hi≤decode hi).trans (decode_mono (le_max_left ..))
    · exact ((mul_le_mul_of_nonpos_right hq h).trans (up_valid _ _)).trans
        (decode_mono (le_max_right ..))
  rw [decode_sub,decode_add]
  exact ⟨by linarith only [low,(abs_le.mp hz).1],by linarith only [hmul,hh',(abs_le.mp hz).2]⟩

end
end FiniteCover
#print axioms FiniteCover.pole_normal_floor
#print axioms FiniteCover.height_bound
#print axioms FiniteCover.face_bounds

