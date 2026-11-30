import FiniteCoverHeightMinor

noncomputable section
namespace FiniteCover

@[simp] theorem height_decode_zero : decode 0=0 := by simp [decode]
theorem decode_nonneg_iff {n : Int} : 0≤decode n ↔ 0≤n := by
  unfold decode
  rw [le_div_iff₀ realScale_pos,zero_mul]
  exact_mod_cast Iff.rfl

private theorem decode_le_iff {n m : Int} : decode n≤decode m ↔ n≤m := by
  unfold decode
  rw [div_le_div_iff_of_pos_right realScale_pos]
  exact_mod_cast Iff.rfl

theorem height_interval_nonneg {i j : Iv} {a b : ℝ} (hi : i.Encloses a) (hj : j.Encloses b)
    (h : 0≤i.lo) (k : 0≤j.lo) : 0≤(i.mul j).lo := by
  have hh := h.trans (decode_le_iff.mp (hi.1.trans hi.2))
  have kk := k.trans (decode_le_iff.mp (hj.1.trans hj.2))
  apply Int.ediv_nonneg _ (by decide)
  exact le_min (le_min (mul_nonneg h k) (mul_nonneg h kk))
    (le_min (mul_nonneg hh k) (mul_nonneg hh kk))

theorem height_diag_floor (d x : Int) :
    decode (d*x*x/(scale*scale)) ≤ decode d*(decode x)^2 := by
  have ff := floor_real (d*x*x) (scale*scale) (by decide)
  unfold decode
  apply (div_le_div_of_nonneg_right ff realScale_pos.le).trans_eq
  push_cast
  change _/ (realScale*realScale) /realScale=_
  ring

theorem height_normalize {a r : ℝ} (h : |a|≤r) : ∃ v : ℝ, |v|≤1 ∧ a=r*v := by
  rcases ((abs_nonneg a).trans h).eq_or_lt with hr|hr
  · have hz : a=0 := abs_nonpos_iff.mp (by linarith only [h,hr])
    exact ⟨0,by norm_num,by simp [hz]⟩
  · refine ⟨a/r,?_,?_⟩
    · rw [abs_div,abs_of_pos hr,div_le_one hr]; exact h
    · field_simp

private theorem lowerSquare (a : Int) {x : ℝ} (hx : |x|≤1) :
    decode (min 0 a) ≤ decode a*x^2 := by
  have hsq : x^2≤1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  rcases le_total 0 a with h|h
  · rw [min_eq_left h,height_decode_zero]
    exact mul_nonneg (decode_nonneg_iff.mpr h) (sq_nonneg x)
  · rw [min_eq_right h]
    have hz : decode a≤0 := by simpa using decode_mono h
    simpa using mul_le_mul_of_nonpos_left hsq hz

private theorem lowerEdge {a : Iv} {A x y : ℝ} (ha : a.Encloses A) (h₀ : 0≤a.lo)
    (hx : |x|≤1) (hy : |y|≤1) : -decode a.hi ≤ A*x*y := by
  have pa := (decode_nonneg_iff.mpr h₀).trans ha.1
  have hxy : |x*y| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul hx hy (abs_nonneg y) (by norm_num : (0:ℝ)≤1)
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp hxy).1 pa
  linarith only [ha.2,hh]

private theorem decode_twice (i : Int) : decode (2*i)=2*decode i := by
  unfold decode; push_cast; ring
theorem decode_neg_three (i : Int) : decode (-3*i)= -3*decode i := by
  unfold decode; push_cast; ring

theorem height_fallback {d e f : Int} {a b c : Iv} {A B C x y z : ℝ}
    (ha : a.Encloses A) (hb : b.Encloses B) (hc : c.Encloses C)
    (h₁ : 0≤a.lo) (h₂ : 0≤b.lo) (h₃ : 0≤c.lo) (hx : |x|≤1) (hy : |y|≤1) (hz : |z|≤1) :
    decode (min 0 d+min 0 e+min 0 f-2*(a.hi+b.hi+c.hi)) ≤
      quadratic (decode d) (decode e) (decode f) A B C x y z := by
  simp only [decode_sub,decode_add,decode_twice]
  unfold quadratic
  linarith only [lowerSquare d hx,lowerSquare e hy,lowerSquare f hz,
    lowerEdge ha h₁ hx hy,lowerEdge hb h₂ hx hz,lowerEdge hc h₃ hy hz]

theorem height_shift {d e f r : Int} {a b c : Iv} {A B C x y z : ℝ}
    (ha : a.Encloses A) (hb : b.Encloses B) (hc : c.Encloses C) (hr : 0≤r)
    (h₁ : 0≤a.lo) (h₂ : 0≤b.lo) (h₃ : 0≤c.lo) (hx : |x|≤1) (hy : |y|≤1) (hz : |z|≤1)
    (hpass : minor (d+r) (e+r) (f+r) a b c=true) :
    decode (-3*r) ≤ quadratic (decode d) (decode e) (decode f) A B C x y z := by
  have h := (minor_sound ha hb hc h₁ h₂ h₃ hpass x y z).1
  simp only [decode_add,quadratic] at h
  rw [decode_neg_three]
  have sq {v : ℝ} (hh : |v|≤1) : v^2≤1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg v) hh 2
  have hn := decode_nonneg_iff.mpr hr
  unfold quadratic
  linarith only [h,mul_le_mul_of_nonneg_left (sq hx) hn,mul_le_mul_of_nonneg_left (sq hy) hn,
    mul_le_mul_of_nonneg_left (sq hz) hn]

end FiniteCover
