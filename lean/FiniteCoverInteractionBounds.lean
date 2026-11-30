import FiniteCoverHeight
import FiniteCoverLeafGeometry
import FiniteCoverPotential
import FiniteFlatten

namespace FiniteCover
noncomputable section
open FiniteTransverse

private def PositiveIv (a : Iv) := 0≤a.lo ∧ 0≤a.hi

private theorem posCeil {a b : Int} (ha : 0≤a) (hb : 0<b) : 0≤ceilDiv a b := by
  have aa : (0:ℝ)≤(a:ℝ) := by exact_mod_cast ha
  have bb : (0:ℝ)≤(b:ℝ) := by exact_mod_cast hb.le
  exact_mod_cast (div_nonneg aa bb).trans (ceil_real a b hb)

private theorem pMul {a b : Iv} (h : PositiveIv a) (k : PositiveIv b) : PositiveIv (a.mul b) := by
  let A := mul_nonneg h.1 k.1
  let B := mul_nonneg h.1 k.2
  let C := mul_nonneg h.2 k.1
  let D := mul_nonneg h.2 k.2
  exact ⟨Int.ediv_nonneg (le_min (le_min A B) (le_min C D)) (by decide),
    posCeil (A.trans ((le_max_left ..).trans (le_max_left ..))) (by decide)⟩

private theorem pAdd {a b : Iv} (h : PositiveIv a) (k : PositiveIv b) : PositiveIv (a.add b) :=
  ⟨add_nonneg h.1 k.1, add_nonneg h.2 k.2⟩

private theorem pTimes {a : Iv} (h : PositiveIv a) (n : Int) (hn : 0≤n) : PositiveIv (a.times n) := by
  rw [Iv.times,if_pos hn]
  exact ⟨mul_nonneg h.1 hn,mul_nonneg h.2 hn⟩

private theorem pHard {a : Iv} (h : PositiveIv a) : PositiveIv (a.divNat 3) :=
  ⟨Int.ediv_nonneg h.1 (by decide),posCeil h.2 (by decide)⟩

/-- Multiplications and roundings preserve the signs of the two derivative intervals. -/
theorem potential_derivative_lo {g : Int} (hg : g<scale) :
    0≤(potential g).slope.lo ∧ 0≤(potential g).curvature.lo := by
  let v : Iv := ⟨scale*scale/(scale-g),ceilDiv (scale*scale) (scale-g)⟩
  have hv : PositiveIv v := ⟨Int.ediv_nonneg (by decide) (by omega),posCeil (by decide) (by omega)⟩
  have h2 := pMul hv hv
  have h4 := pMul h2 h2
  have h8 := pMul h4 h4
  have h16 := pMul h8 h8
  have h32 := pMul h16 h16
  have hs := pMul h8 h2
  have hh := pHard (pMul h32 h32)
  exact ⟨(pMul (pAdd (pTimes hs 10 (by decide)) (pTimes hh 64 (by decide))) hv).1,
    (pMul (pAdd (pTimes hs 110 (by decide)) (pTimes hh 4160 (by decide))) h2).1⟩

theorem reference_below_scale (t : TaylorTerm) : reference t<scale :=
  (min_le_left ..).trans_lt (by decide)

theorem decode_lt_one {r : Int} (hr : r<scale) : decode r<1 := by
  rw [←decode_one]
  apply (div_lt_div_iff_of_pos_right realScale_pos).mpr
  exact_mod_cast hr

private theorem positivePart {s : ℝ} {G : Int} (hs : s≤decode G) :
    max s 0≤decode (max 0 G) :=
  max_le (hs.trans (decode_mono (le_max_right ..))) (decode_nonneg (le_max_left ..))

/-- Upper rounding of a radial loss, with multiplicity one or two. -/
theorem interaction_loss {k s : ℝ} {K G : Int} (n : Int) (hn : 0≤n)
    (hk : 0≤k) (hK : k≤decode K) (hG : s≤decode G) :
    (n:ℝ)*k*max s 0/(1+decode qMin) ≤
      decode (ceilDiv (n*K*max 0 G) (scale+qMin)) := by
  have pn : (0:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have dq : 0≤decode qMin := decode_nonneg (by decide)
  have h := div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hK pn)
    (positivePart hG) (le_max_right ..) (mul_nonneg pn (hk.trans hK))) (by linarith : 0≤1+decode qMin)
  apply h.trans
  have round := div_le_div_of_nonneg_right
    (ceil_real (n*K*max 0 G) (scale+qMin) (by decide)) realScale_pos.le
  refine le_trans (le_of_eq ?_) round
  unfold decode
  simp only [Int.cast_mul,Int.cast_add]
  rw [show (scale:ℝ)=realScale by rfl]
  field_simp [realScale_pos.ne',show realScale+(qMin:ℝ)≠0 by
    have q : (0:ℝ)≤(qMin:ℝ) := by exact_mod_cast (show (0:Int)≤qMin by decide)
    linarith only [realScale_pos,q]]

/-- Downward rounded common height curvature for one symmetric pole pair. -/
theorem interaction_gain {um mt : Int} {m h v : ℝ} (hm : 0≤m) (hu : m≤decode um)
    (hn : m^2+h^2=1) (hmt : mt<scale) (hl : decode mt≤v) (hv : v<1) :
    decode (down (scale-up um um) (potential mt).curvature.lo) ≤ curvature v*h^2 := by
  have cc := ((potential_sound hmt).2.2.1).trans (FiniteFlatten.curvature_mono hl hv)
  have cp := decode_nonneg (potential_derivative_lo hmt).2
  have uu := (mul_le_mul hu hu hm (hm.trans hu)).trans (up_valid um um)
  have hs : decode (scale-up um um)≤h^2 := by rw [decode_sub,decode_one]; nlinarith only [hn,uu]
  convert (down_valid _ _).trans
    ((mul_le_mul_of_nonneg_right hs cp).trans (mul_le_mul_of_nonneg_left cc (sq_nonneg h))) using 1
  ring

end
end FiniteCover
