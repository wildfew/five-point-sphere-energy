import FiveRiesz

namespace FiniteTransverse
open FiveRiesz
noncomputable section

def slope (v : ℝ) : ℝ := 10/(1-v)^11 + (64/3)/(1-v)^65
def curvature (v : ℝ) : ℝ := 110/(1-v)^12 + (4160/3)/(1-v)^66

private theorem tangent_one (n : ℕ) {r s : ℝ} (hr : r<1) (hs : s<1) :
    powerKernel n (1-r) + (n:ℝ)/(1-r)^(n+1)*(s-r) ≤ powerKernel n (1-s) := by
  have h := powerTangent n (x:=1-r) (y:=1-s) (by linarith) (by linarith)
  convert h using 1
  unfold powerKernel
  rw [pow_succ]
  have hz : (1-r) ≠ 0 := by linarith
  field_simp [hz, pow_ne_zero n hz]
  <;> ring

theorem tangent {r s : ℝ} (hr : r<1) (hs : s<1) :
    mixture r + slope r * (s-r) ≤ mixture s := by
  unfold mixture slope
  have h₁ := tangent_one 10 hr hs
  have h₂ := tangent_one 64 hr hs
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at h₁ h₂
  convert add_le_add h₁ (div_le_div_of_nonneg_right h₂ (by norm_num : (0:ℝ) ≤ 3)) using 1 <;>
    simp only [div_eq_mul_inv] <;> ring

theorem slope_pos {r : ℝ} (hr : r<1) : 0<slope r := by
  have h : 0<1-r := by linarith
  dsimp [slope]; positivity

private theorem centered (n : ℕ) (t : ℝ) (hn : 1≤n) (ht : -1<t) (ht' : t<1)
    (heven : 2+(n:ℝ)*((n:ℝ)-1)*t^2 ≤ (1+t)^n+(1-t)^n) :
    2+(n:ℝ)*((n:ℝ)+1)*t^2 ≤ 1/(1-t)^n+1/(1+t)^n := by
  have hp : 0<1+t := by linarith
  have hm : 0<1-t := by linarith
  have hd : 0<1-t^2 := by nlinarith [mul_pos hp hm]
  have ha := powerTangent n (x:=(1:ℝ)) (y:=1-t^2) (by norm_num) hd
  simp [powerKernel] at ha
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn'' : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr hn'
  have hL : 0 ≤ 2+(n:ℝ)*((n:ℝ)-1)*t^2 := by positivity
  have hprod := mul_le_mul heven ha (by positivity) ((le_trans hL heven))
  have hden : ((1+t)^n+(1-t)^n) * (1/(1-t^2)^n) = 1/(1-t)^n+1/(1+t)^n := by
    rw [show 1-t^2=(1+t)*(1-t) by ring, mul_pow]
    field_simp
  have hrem : 0 ≤ ((n:ℝ)*((n:ℝ)-1)*t^2)*((n:ℝ)*t^2) := by positivity
  rw [← hden, one_div]
  apply le_trans _ hprod
  nlinarith only [hrem]

private theorem unscale (n : ℕ) {v d : ℝ} (hp : v+d<1) (hm : v-d<1)
    (hle : 2+(n:ℝ)*((n:ℝ)+1)*(d/(1-v))^2 ≤
      1/(1-d/(1-v))^n+1/(1+d/(1-v))^n) :
    2*powerKernel n (1-v)+(n:ℝ)*((n:ℝ)+1)/(1-v)^(n+2)*d^2 ≤
      powerKernel n (1-(v+d))+powerKernel n (1-(v-d)) := by
  have h : 0<1-v := by linarith
  have ha : (1-v)*(1-d/(1-v))=1-(v+d) := by field_simp; ring
  have hb : (1-v)*(1+d/(1-v))=1-(v-d) := by field_simp; ring
  have k := (div_le_div_iff_of_pos_right (pow_pos h n)).mpr hle
  unfold powerKernel
  rw [← ha, ← hb, mul_pow, mul_pow, pow_add]
  convert k using 1 <;> simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow] <;> ring

/-- The actual symmetric pair has a quadratic surplus even when its
two arguments differ. The endpoints may be anywhere below the collision. -/
theorem pair_curvature {v d : ℝ} (hp : v+d<1) (hm : v-d<1) :
    2*mixture v + curvature v * d^2 ≤ mixture (v+d) + mixture (v-d) := by
  have hv : 0<1-v := by linarith
  have hL : -1<d/(1-v) := (lt_div_iff₀ hv).mpr (by linarith)
  have hR : d/(1-v)<1 := (div_lt_iff₀ hv).mpr (by linarith)
  let t := d/(1-v)
  have h10 : 2+(10:ℝ)*(10-1)*t^2 ≤ (1+t)^10+(1-t)^10 := by
    apply sub_nonneg.mp; ring_nf; positivity
  have h64 : 2+(64:ℝ)*(64-1)*t^2 ≤ (1+t)^64+(1-t)^64 := by
    apply sub_nonneg.mp; ring_nf; positivity
  have hs := unscale 10 hp hm (centered 10 t (by decide) hL hR (by norm_num at h10 ⊢; exact h10))
  have hh := unscale 64 hp hm (centered 64 t (by decide) hL hR (by norm_num at h64 ⊢; exact h64))
  unfold curvature mixture
  norm_num at hs hh
  convert add_le_add hs (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 3)) using 1 <;>
    simp only [div_eq_mul_inv] <;> ring

/-- Loss of horizontal radius when a unit point has height z. -/
theorem radial_defect {q z Q : ℝ} (hq : Q≤q) (hQ : 0≤Q) (hq1 : q≤1)
    (hnorm : q^2+z^2=1) : 1-q ≤ z^2/(1+Q) := by
  apply (le_div_iff₀ (by linarith : 0<1+Q)).mpr
  nlinarith only [hnorm, mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hq)]

private theorem radial_scaled (s : ℝ) {r D : ℝ} (hr : r≤1) (hD : 1-r≤D) :
    s-max s 0*D ≤ r*s := by
  have h := mul_le_mul (le_max_left s 0) hD (sub_nonneg.mpr hr) (le_max_right s 0)
  linarith only [h]

def support (r s : ℝ) := mixture r + slope r*(s-r)

/-- Each pole pair contributes its projected support line and a height
penalty plus the strictly positive curvature surplus. -/
theorem pole_bound {r s q z h Q : ℝ} (hr : r<1)
    (hq : Q≤q) (hQ : 0≤Q) (hq1 : q≤1) (norm : q^2+z^2=1)
    (hp : q*s+h*z<1) (hm : q*s-h*z<1) :
    2*support r s - 2*slope r*(max s 0)*(z^2/(1+Q)) + curvature (q*s)*(h*z)^2
      ≤ mixture (q*s+h*z)+mixture (q*s-h*z) := by
  have h₁ := tangent hr (show q*s<1 by linarith)
  have h₂ := pair_curvature hp hm
  have h₃ := mul_le_mul_of_nonneg_left (radial_scaled s hq1 (radial_defect hq hQ hq1 norm))
    (slope_pos hr).le
  unfold support
  nlinarith only [h₁,h₂,h₃]

/-- Supporting-line lower bound for one edge between the other three vertices. -/
theorem edge_bound {r s q p z t Q : ℝ} (hr : r<1) (hQ : 0≤Q)
    (hq : Q≤q) (hp : Q≤p) (h1 : q≤1) (h2 : p≤1)
    (hz : q^2+z^2=1) (ht : p^2+t^2=1) (he : q*p*s+z*t<1) :
    support r s + slope r*(z*t) - slope r*(max s 0)*(z^2/(1+Q)+t^2/(1+Q))
      ≤ mixture (q*p*s+z*t) := by
  have d₁ := radial_defect hq hQ h1 hz
  have d₂ := radial_defect hp hQ h2 ht
  have prodpos := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have hpq : q*p≤1 := (mul_le_mul h1 h2 (hQ.trans hp) (by norm_num)).trans_eq (one_mul 1)
  have defect : 1-q*p≤z^2/(1+Q)+t^2/(1+Q) := by nlinarith only [d₁,d₂,prodpos]
  have h := mul_le_mul_of_nonneg_left (radial_scaled s hpq defect) (slope_pos hr).le
  unfold support
  nlinarith only [tangent hr he, h]

#print axioms pole_bound
#print axioms edge_bound
#print axioms tangent
#print axioms pair_curvature
end
end FiniteTransverse
