import FiveRiesz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
open Set
namespace FiveFiniteLocal

def ip (n : ℕ) (t : ℝ) := ((1-t)⁻¹)^n
def f (t : ℝ) := ip 10 t + ip 64 t / 3
def f₁ (t : ℝ) := 10*ip 11 t + 64*ip 65 t/3
def f₂ (t : ℝ) := 110*ip 12 t + 4160*ip 66 t/3
def P (x y : ℝ) := 2*f (-x)+2*f (-y)+4*f (x*y)+f (2*x^2-1)+f (2*y^2-1)
def G (x y : ℝ) := -2*f₁ (-x)+4*y*f₁ (x*y)+4*x*f₁ (2*x^2-1)
def diag (x y : ℝ) := 2*f₂ (-x)+4*y^2*f₂ (x*y)+4*f₁ (2*x^2-1)+16*x^2*f₂ (2*x^2-1)
def cross (x y : ℝ) := 4*f₁ (x*y)+4*x*y*f₂ (x*y)

theorem P_eq_pairs (x y : ℝ) : P x y = FiveRiesz.pairs x y := by
  simp [P,f,ip,FiveRiesz.pairs,FiveRiesz.mixture,FiveRiesz.powerKernel,one_div,inv_pow]

theorem P_swap (x y : ℝ) : P x y=P y x := by unfold P; rw [mul_comm x y]; ring

theorem ip_deriv (n : ℕ) {s : ℝ} (hs : s<1) :
    HasDerivAt (ip (n+1)) (((n+1:ℕ):ℝ)*ip (n+2) s) s := by
  have h := ((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).inv (sub_ne_zero.mpr hs.ne')
  have hh : HasDerivAt (fun t:ℝ=>(1-t)⁻¹) (((1-s)⁻¹)^2) s := by
    convert h using 1
    simp [one_div,inv_pow,sub_eq_add_neg]
  convert hh.pow (n+1) using 1
  simp [ip,pow_succ]
  ring

theorem f_deriv {s : ℝ} (hs : s<1) : HasDerivAt f (f₁ s) s := by
  exact (ip_deriv 9 hs).add ((ip_deriv 63 hs).div_const 3)

theorem f₁_deriv {s : ℝ} (hs : s<1) : HasDerivAt f₁ (f₂ s) s := by
  convert ((ip_deriv 10 hs).const_mul 10).add (((ip_deriv 64 hs).const_mul 64).div_const 3) using 1
  norm_num [f₂]
  ring

theorem partial_P {x y : ℝ} (h1 : -x<1) (h2 : x*y<1) (h3 : 2*x^2-1<1) :
    HasDerivAt (fun z => P z y) (G x y) x := by
  have hId := hasDerivAt_id x
  have ha := (f_deriv h1).comp x hId.neg
  have hb := (f_deriv h2).comp x (hId.mul_const y)
  have hc := (f_deriv h3).comp x (((hId.pow 2).const_mul 2).sub_const 1)
  convert (((ha.const_mul 2).add_const (2*f (-y))).add (hb.const_mul 4)).add hc |>.add_const (f (2*y^2-1)) using 1
  simp [G]
  ring

theorem partial_diag {x y : ℝ} (h1 : -x<1) (h2 : x*y<1) (h3 : 2*x^2-1<1) :
    HasDerivAt (fun z => G z y) (diag x y) x := by
  have hId := hasDerivAt_id x
  have ha := (f₁_deriv h1).comp x hId.neg
  have hb := (f₁_deriv h2).comp x (hId.mul_const y)
  have hc := (f₁_deriv h3).comp x (((hId.pow 2).const_mul 2).sub_const 1)
  convert (((ha.const_mul (-2)).add (hb.const_mul (4*y))).add ((hId.const_mul 4).mul hc)) using 1
  simp [diag]
  ring

theorem partial_cross {x y : ℝ} (h : x*y<1) :
    HasDerivAt (fun z => G x z) (cross x y) y := by
  have hId := hasDerivAt_id y
  have hb := (f₁_deriv h).comp y (hId.const_mul x)
  convert (((hId.const_mul 4).mul hb).const_add (-2*f₁ (-x))).add_const (4*x*f₁ (2*x^2-1)) using 1
  simp [cross]
  ring

theorem ip_mono (n : ℕ) {a b : ℝ} (h : a≤b) (hb : b<1) : ip n a ≤ ip n b := by
  unfold ip
  exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) ((inv_le_inv₀ (by linarith) (by linarith)).mpr (by linarith)) n

theorem f_mono {a b : ℝ} (h : a≤b) (hb : b<1) : f a ≤ f b := by
  unfold f; linarith only [ip_mono 10 h hb,ip_mono 64 h hb]
theorem f₁_mono {a b : ℝ} (h : a≤b) (hb : b<1) : f₁ a ≤ f₁ b := by
  unfold f₁; linarith only [ip_mono 11 h hb,ip_mono 65 h hb]
theorem f₂_mono {a b : ℝ} (h : a≤b) (hb : b<1) : f₂ a ≤ f₂ b := by
  unfold f₂; linarith only [ip_mono 12 h hb,ip_mono 66 h hb]
theorem f₁_nonneg {t : ℝ} (ht : t<1) : 0≤ f₁ t := by
  have : 0 < 1-t := by linarith
  unfold f₁ ip
  positivity
theorem f₂_nonneg {t : ℝ} (ht : t<1) : 0≤ f₂ t := by
  have : 0 < 1-t := by linarith
  unfold f₂ ip
  positivity

theorem cross_monotone {x y z : ℝ} (hx : 0≤x) (hy : 0≤y) (hyz : y≤z) (h : x*z<1) :
    G x y ≤ G x z := by
  have hxy := mul_le_mul_of_nonneg_left hyz hx
  have hh := mul_le_mul hyz (f₁_mono hxy h) (f₁_nonneg (hxy.trans_lt h)) (hy.trans hyz)
  unfold G; linarith only [hh]

theorem diag_lower {x y xh yl : ℝ} (hx : 0≤x) (hy : 0≤yl) (hxx : x≤xh)
    (hyy : yl≤y) (hc : x*y<1) (hd : 2*x^2-1<1) :
    2*f₂ (-xh)+4*yl^2*f₂ 0 ≤ diag x y := by
  have hbase := f₂_mono (neg_le_neg hxx) (by linarith : -x<1)
  have hz := mul_nonneg hx (hy.trans hyy)
  have hmul := mul_le_mul (pow_le_pow_left₀ hy hyy 2)
    (f₂_mono hz hc) (f₂_nonneg (by norm_num : (0:ℝ)<1)) (sq_nonneg y)
  unfold diag
  linarith only [hbase,hmul,f₁_nonneg hd,mul_nonneg (sq_nonneg x) (f₂_nonneg hd)]

theorem cross_bounds {x y : ℝ} (hxy : 0≤x*y) (hh : x*y≤0.00358) :
    0≤cross x y ∧ cross x y ≤177 := by
  have hr : x*y<1 := lt_of_le_of_lt hh (by norm_num)
  have hm := mul_le_mul hh (f₂_mono hh (by norm_num)) (f₂_nonneg hr) (by norm_num)
  have h₁ := f₁_mono hh (by norm_num)
  have hn : 4*f₁ 0.00358+4*0.00358*f₂ 0.00358 ≤ 177 := by norm_num [f₁,f₂,ip]
  unfold cross
  constructor
  · linarith only [f₁_nonneg hr,mul_nonneg hxy (f₂_nonneg hr)]
  · linarith only [h₁,hm,hn]

theorem power_enclosure {t : ℝ} (n d k l u s : ℕ)
    (hd : 0<d) (hk : 0<k) (hs : 0<s) (ht : (1-t)*(d:ℝ)=k)
    (hl : l*k^n ≤ s*d^n) (hu : s*d^n ≤ u*k^n) :
    (l:ℝ)/s ≤ ip n t ∧ ip n t ≤ (u:ℝ)/s := by
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hs' : 0<(s:ℝ) := by exact_mod_cast hs
  have he : 1-t=(k:ℝ)/d := (eq_div_iff hd'.ne').mpr ht
  rw [ip,he,inv_div,div_pow]
  constructor
  · apply (div_le_div_iff₀ hs' (pow_pos hk' _)).mpr
    have H : (l:ℝ)*(k:ℝ)^n ≤ (s:ℝ)*(d:ℝ)^n := by exact_mod_cast hl
    linarith only [H]
  · apply (div_le_div_iff₀ (pow_pos hk' _) hs').mpr
    have H : (s:ℝ)*(d:ℝ)^n ≤ (u:ℝ)*(k:ℝ)^n := by exact_mod_cast hu
    linarith only [H]

end FiveFiniteLocal
