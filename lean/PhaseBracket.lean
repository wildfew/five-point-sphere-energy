import PhaseRoot

noncomputable section
namespace FivePhase

private def taylorSum (x : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, x^(i+1)/((i:ℚ)+1)

private def taylorError (x : ℚ) (n : ℕ) : ℚ := |x|^(n+1)/(1-|x|)

private theorem log_interval (q lo hi : ℚ) (n : ℕ) (hx : |1-q|<1)
    (hl : lo ≤ -taylorSum (1-q) n-taylorError (1-q) n)
    (hh : -taylorSum (1-q) n+taylorError (1-q) n ≤ hi) :
    (lo:ℝ) ≤ Real.log (q:ℝ) ∧ Real.log (q:ℝ) ≤ (hi:ℝ) := by
  have hs : ((taylorSum (1-q) n : ℚ):ℝ) =
      ∑ i ∈ Finset.range n, (1-(q:ℝ))^(i+1)/((i:ℝ)+1) := by
    unfold taylorSum
    push_cast
    rfl
  have he : ((taylorError (1-q) n : ℚ):ℝ) = |1-(q:ℝ)|^(n+1)/(1-|1-(q:ℝ)|) := by
    unfold taylorError
    push_cast
    rfl
  have ht := Real.abs_log_sub_add_sum_range_le
      (show |1-(q:ℝ)|<1 by exact_mod_cast hx) n
  rw [show 1-(1-(q:ℝ))=(q:ℝ) by ring,←hs,←he] at ht
  have hlow : (lo:ℝ) ≤ -(taylorSum (1-q) n : ℝ)-(taylorError (1-q) n : ℝ) := by exact_mod_cast hl
  have hhigh : -(taylorSum (1-q) n : ℝ)+(taylorError (1-q) n : ℝ) ≤ (hi:ℝ) := by exact_mod_cast hh
  rcases abs_le.mp ht with ⟨h1,h2⟩
  constructor <;> linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem log_left :
    (-1106749426/1000000000:ℝ) ≤ Real.log (33063196/100000000) ∧
      Real.log (33063196/100000000) ≤ (-1106749425/1000000000:ℝ) := by
  have h := log_interval (33063196/100000000) (-1106749426/1000000000)
    (-1106749425/1000000000) 64 (by norm_num)
    (by norm_num [taylorSum,taylorError,Finset.sum_range_succ])
    (by norm_num [taylorSum,taylorError,Finset.sum_range_succ])
  simpa only [Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem log_right :
    (-1106749366/1000000000:ℝ) ≤ Real.log (33063198/100000000) ∧
      Real.log (33063198/100000000) ≤ (-1106749365/1000000000:ℝ) := by
  have h := log_interval (33063198/100000000) (-1106749366/1000000000)
    (-1106749365/1000000000) 64 (by norm_num)
    (by norm_num [taylorSum,taylorError,Finset.sum_range_succ])
    (by norm_num [taylorSum,taylorError,Finset.sum_range_succ])
  simpa only [Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem log_left_complement :
    (156463466/1000000000:ℝ) ≤ Real.log (116936804/100000000) ∧
      Real.log (116936804/100000000) ≤ (156463467/1000000000:ℝ) := by
  have h := log_interval (116936804/100000000) (156463466/1000000000)
    (156463467/1000000000) 18 (by norm_num)
    (by norm_num [taylorSum,taylorError,Finset.sum_range_succ])
    (by norm_num [taylorSum,taylorError,Finset.sum_range_succ])
  simpa only [Rat.cast_div,Rat.cast_ofNat] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem log_right_complement :
    (156463449/1000000000:ℝ) ≤ Real.log (116936802/100000000) ∧
      Real.log (116936802/100000000) ≤ (156463450/1000000000:ℝ) := by
  have h := log_interval (116936802/100000000) (156463449/1000000000)
    (156463450/1000000000) 18 (by norm_num)
    (by norm_num [taylorSum,taylorError,Finset.sum_range_succ])
    (by norm_num [taylorSum,taylorError,Finset.sum_range_succ])
  simpa only [Rat.cast_div,Rat.cast_ofNat] using h

/-- Rational enclosures of the transcendental root and its corresponding
critical inverse scale, using kernel-reduced rational Taylor bounds. -/
theorem certified_crossing_bounds {q : ℝ} (hq : 0<q) (hq' : q<1/2)
    (he : rootEquation q=0) :
    33063196/100000000 < q ∧ q < 33063198/100000000 ∧
    12773629/100000000 < q/(2*(-Real.log q)*(3/2-q)) ∧
    q/(2*(-Real.log q)*(3/2-q)) < 12773632/100000000 := by
  have hl : 0 < rootEquation (33063196/100000000) := by
    unfold rootEquation
    rw [show (3/2:ℝ)-33063196/100000000=116936804/100000000 by norm_num]
    linarith only [log_left.1,log_left_complement.1]
  have hr : rootEquation (33063198/100000000)<0 := by
    unfold rootEquation
    rw [show (3/2:ℝ)-33063198/100000000=116936802/100000000 by norm_num]
    linarith only [log_right.2,log_right_complement.2]
  have hL : 33063196/100000000 < q := by
    by_contra! h
    have hu := root_strictAnti.antitoneOn ⟨hq,hq'⟩
        (show (33063196/100000000:ℝ) ∈ Set.Ioo 0 (1/2) by constructor <;> norm_num) h
    linarith
  have hR : q < 33063198/100000000 := by
    by_contra! h
    have hu := root_strictAnti.antitoneOn
        (show (33063198/100000000:ℝ) ∈ Set.Ioo 0 (1/2) by constructor <;> norm_num) ⟨hq,hq'⟩ h
    linarith
  have hlogL := Real.log_lt_log (by norm_num : (0:ℝ)<33063196/100000000) hL
  have hlogR := Real.log_lt_log hq hR
  have hs : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq (by linarith))
  have hv : 0 < 3/2-q := by linarith
  have hden := mul_pos (mul_pos (show (0:ℝ)<2 by norm_num) hs) hv
  have dU := mul_le_mul (show 2*(-Real.log q) ≤ 2*(1106749426/1000000000) by
      linarith only [hlogL,log_left.1])
      (show 3/2-q ≤ 116936804/100000000 by linarith only [hL])
      hv.le (by norm_num : (0:ℝ)≤2*(1106749426/1000000000))
  have dL := mul_le_mul (show 2*(1106749365/1000000000) ≤ 2*(-Real.log q) by
      linarith only [hlogR,log_right.2])
      (show 116936802/100000000 ≤ 3/2-q by linarith only [hR])
      (by norm_num : (0:ℝ)≤116936802/100000000) (by linarith : 0≤2*(-Real.log q))
  exact ⟨hL,hR,(lt_div_iff₀ hden).mpr (by nlinarith only [dU,hL]),
              (div_lt_iff₀ hden).mpr (by nlinarith only [dL,hR])⟩

end FivePhase

#print axioms FivePhase.certified_crossing_bounds
