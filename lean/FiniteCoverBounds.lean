import FiniteCoverArithmetic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FiniteCover

noncomputable section
def realScale : ℝ := (scale:Int)
def decode (n : Int) : ℝ := (n:ℝ)/realScale
def Iv.Encloses (a : Iv) (x : ℝ) : Prop := decode a.lo≤x ∧ x≤decode a.hi

theorem realScale_pos : 0<realScale := by norm_num [realScale,scale]
theorem decode_mono {a b : Int} (h : a≤b) : decode a≤decode b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) realScale_pos.le

@[simp] theorem decode_add (a b : Int) : decode (a+b)=decode a+decode b := by
  simp [decode,add_div]
@[simp] theorem decode_neg (a : Int) : decode (-a) = -decode a := by simp [decode,neg_div]
@[simp] theorem decode_sub (a b : Int) : decode (a-b)=decode a-decode b := by simp [decode,sub_div]

theorem floor_real (a b : Int) (hb : 0<b) :
    ((a/b:Int):ℝ) ≤ (a:ℝ)/(b:ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).2
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem ceil_real (a b : Int) (hb : 0<b) :
    (a:ℝ)/(b:ℝ) ≤ ((ceilDiv a b:Int):ℝ) := by
  have h := floor_real (-a) b hb
  rw [Int.cast_neg,neg_div] at h
  unfold ceilDiv
  rw [Int.cast_neg]
  linarith

theorem down_valid (a b : Int) : decode (down a b)≤decode a*decode b := by
  have H := floor_real (a*b) scale (by decide)
  unfold down decode
  rw [div_mul_div_comm]
  calc
    _ ≤ ((((a*b:Int):ℝ)/(scale:ℝ))/realScale) :=
      div_le_div_of_nonneg_right H realScale_pos.le
    _ = _ := by simp [realScale,div_div]

theorem up_valid (a b : Int) : decode a*decode b≤decode (up a b) := by
  have H := ceil_real (a*b) scale (by decide)
  unfold up decode
  rw [div_mul_div_comm]
  calc
    _ = ((((a*b:Int):ℝ)/(scale:ℝ))/realScale) := by simp [realScale,div_div]
    _ ≤ _ := div_le_div_of_nonneg_right H realScale_pos.le

theorem enclose_exact (n : Int) : (exactI n).Encloses (decode n) := ⟨le_rfl,le_rfl⟩

theorem Iv.Encloses.add {i j : Iv} {a b : ℝ} (h : i.Encloses a) (k : j.Encloses b) :
    (i.add j).Encloses (a+b) := by
  simpa [Iv.add,Encloses] using And.intro (add_le_add h.1 k.1) (add_le_add h.2 k.2)

theorem Iv.Encloses.neg {i : Iv} {a : ℝ} (h : i.Encloses a) : i.neg.Encloses (-a) := by
  simpa [Iv.neg,Encloses] using And.intro (neg_le_neg h.2) (neg_le_neg h.1)

theorem Iv.Encloses.sub {i j : Iv} {a b : ℝ} (h : i.Encloses a) (k : j.Encloses b) :
    (i.sub j).Encloses (a-b) := by
  simpa [Iv.sub,Encloses] using And.intro (sub_le_sub h.1 k.2) (sub_le_sub h.2 k.1)

private theorem linear_lower {l v h k acc : ℝ} (hl : l≤v) (hh : v≤h)
    (a : acc≤l*k) (b : acc≤h*k) : acc≤v*k := by
  rcases le_total 0 k with hp | hn
  · exact a.trans (mul_le_mul_of_nonneg_right hl hp)
  · exact b.trans (mul_le_mul_of_nonpos_right hh hn)

private theorem linear_upper {l v h k acc : ℝ} (hl : l≤v) (hh : v≤h)
    (a : l*k≤acc) (b : h*k≤acc) : v*k≤acc := by
  rcases le_total 0 k with hp | hn
  · exact (mul_le_mul_of_nonneg_right hh hp).trans b
  · exact (mul_le_mul_of_nonpos_right hl hn).trans a

theorem Iv.Encloses.mul {i j : Iv} {a b : ℝ} (h : i.Encloses a) (k : j.Encloses b) :
    (i.mul j).Encloses (a*b) := by
  let m := min (min (i.lo*j.lo) (i.lo*j.hi)) (min (i.hi*j.lo) (i.hi*j.hi))
  let M := max (max (i.lo*j.lo) (i.lo*j.hi)) (max (i.hi*j.lo) (i.hi*j.hi))
  have lo (x y : Int) (hz : m≤x*y) : decode (i.mul j).lo≤decode x*decode y := by
    have hcast : (m:ℝ) ≤ (x:ℝ)*(y:ℝ) := by exact_mod_cast hz
    change ((m/scale:Int):ℝ)/realScale ≤ _
    apply (div_le_div_of_nonneg_right (floor_real m scale (by decide)) realScale_pos.le).trans
    rw [div_div]
    unfold decode
    rw [div_mul_div_comm]
    exact div_le_div_of_nonneg_right hcast (mul_nonneg realScale_pos.le realScale_pos.le)
  have hi (x y : Int) (hz : x*y≤M) : decode x*decode y≤decode (i.mul j).hi := by
    have hcast : (x:ℝ)*(y:ℝ) ≤ (M:ℝ) := by exact_mod_cast hz
    change _ ≤ ((ceilDiv M scale:Int):ℝ)/realScale
    apply le_trans _ (div_le_div_of_nonneg_right (ceil_real M scale (by decide)) realScale_pos.le)
    unfold decode
    rw [div_mul_div_comm,div_div]
    exact div_le_div_of_nonneg_right hcast (mul_nonneg realScale_pos.le realScale_pos.le)
  constructor
  · apply linear_lower h.1 h.2
    · rw [mul_comm]
      exact linear_lower k.1 k.2 (by rw [mul_comm]; exact lo _ _ ((min_le_left ..).trans (min_le_left ..)))
        (by rw [mul_comm]; exact lo _ _ ((min_le_left ..).trans (min_le_right ..)))
    · rw [mul_comm]
      exact linear_lower k.1 k.2 (by rw [mul_comm]; exact lo _ _ ((min_le_right ..).trans (min_le_left ..)))
        (by rw [mul_comm]; exact lo _ _ ((min_le_right ..).trans (min_le_right ..)))
  · apply linear_upper h.1 h.2
    · rw [mul_comm]
      exact linear_upper k.1 k.2 (by rw [mul_comm]; exact hi _ _ ((le_max_left ..).trans (le_max_left ..)))
        (by rw [mul_comm]; exact hi _ _ ((le_max_right ..).trans (le_max_left ..)))
    · rw [mul_comm]
      exact linear_upper k.1 k.2 (by rw [mul_comm]; exact hi _ _ ((le_max_left ..).trans (le_max_right ..)))
        (by rw [mul_comm]; exact hi _ _ ((le_max_right ..).trans (le_max_right ..)))

theorem Iv.Encloses.timesNat {i : Iv} {a : ℝ} (h : i.Encloses a) (n : Nat) :
    (i.times (n:Int)).Encloses (a*(n:ℝ)) := by
  have hn : (0:Int)≤(n:Int) := by exact_mod_cast Nat.zero_le n
  have hnr : (0:ℝ)≤(n:ℝ) := by positivity
  unfold Iv.times
  rw [if_pos hn]
  have eq (v : Int) : decode (v*(n:Int))=decode v*(n:ℝ) := by
    unfold decode
    push_cast
    ring
  constructor
  · exact (eq _).le.trans (mul_le_mul_of_nonneg_right h.1 hnr)
  · exact (mul_le_mul_of_nonneg_right h.2 hnr).trans (eq _).ge

theorem Iv.Encloses.divNat {i : Iv} {a : ℝ} (h : i.Encloses a) {n : Nat} (hn : 0<n) :
    (i.divNat n).Encloses (a/(n:ℝ)) := by
  have hp : (0:Int)<(n:Int) := by exact_mod_cast hn
  have hq : (0:ℝ)≤(n:ℝ) := by positivity
  have eq (v : Int) : ((v:ℝ)/(n:ℝ))/realScale = decode v/(n:ℝ) := by
    unfold decode
    ring
  constructor
  · apply le_trans _ (div_le_div_of_nonneg_right h.1 hq)
    rw [← eq]
    exact div_le_div_of_nonneg_right (floor_real _ _ hp) realScale_pos.le
  · apply (div_le_div_of_nonneg_right h.2 hq).trans
    rw [← eq]
    exact div_le_div_of_nonneg_right (ceil_real _ _ hp) realScale_pos.le

end
end FiniteCover

