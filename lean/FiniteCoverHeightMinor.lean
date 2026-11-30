import FiniteCoverBounds
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace FiniteCover

def quadratic (d e f a b c x y z : ℝ) :=
  d*x^2+e*y^2+f*z^2+2*a*x*y+2*b*x*z+2*c*y*z

private theorem sylvester {d e f a b c : ℝ} (hd : 0<d) (h₂ : a*a<d*e)
    (h₃ : d*c*c+e*b*b+f*a*a < d*e*f+2*a*b*c) (x y z : ℝ) :
    0 ≤ quadratic d e f a b c x y z ∧
    (quadratic d e f a b c x y z=0 → x=0 ∧ y=0 ∧ z=0) := by
  let k := d*e-a*a
  let det := d*e*f+2*a*b*c-(d*c*c+e*b*b+f*a*a)
  have hk : 0<k := sub_pos.mpr h₂
  have hh : 0<det := sub_pos.mpr h₃
  have identity : d*k*quadratic d e f a b c x y z =
      k*(d*x+a*y+b*z)^2+(k*y+(d*c-a*b)*z)^2+d*det*z^2 := by
    unfold quadratic
    dsimp [k,det]
    ring
  have p := mul_nonneg hk.le (sq_nonneg (d*x+a*y+b*z))
  have q := sq_nonneg (k*y+(d*c-a*b)*z)
  have r := mul_nonneg (mul_pos hd hh).le (sq_nonneg z)
  constructor
  · apply nonneg_of_mul_nonneg_right (a:=d*k) _ (mul_pos hd hk)
    rw [identity]; exact add_nonneg (add_nonneg p q) r
  · intro h
    rw [h,mul_zero] at identity
    have hz : z=0 := by
      by_contra hn
      linarith only [identity,p,q,mul_pos (mul_pos hd hh) (sq_pos_of_ne_zero hn)]
    subst z
    simp only [mul_zero,zero_pow (by decide : 2≠0),add_zero] at identity
    have hy : y=0 := by
      by_contra hn
      have me := sq_pos_of_ne_zero (mul_ne_zero hk.ne' hn)
      linarith only [identity,me,mul_nonneg hk.le (sq_nonneg (d*x+a*y))]
    subst y
    simp only [mul_zero,zero_pow (by decide : 2≠0),add_zero] at identity
    have hx : x=0 := by
      by_contra hn
      linarith only [identity,mul_pos hk (sq_pos_of_ne_zero (mul_ne_zero hd.ne' hn))]
    exact ⟨hx,rfl,rfl⟩

private theorem rawBounds {a : Iv} {v : ℝ} (h : a.Encloses v) :
    (a.lo:ℝ)≤realScale*v ∧ realScale*v≤(a.hi:ℝ) := by
  unfold Iv.Encloses decode at h
  exact ⟨by simpa [mul_comm] using (div_le_iff₀ realScale_pos).mp h.1,
    by simpa [mul_comm] using (le_div_iff₀ realScale_pos).mp h.2⟩

theorem minor_sound {d e f : Int} {a b c : Iv} {A B C : ℝ}
    (ha : a.Encloses A) (hb : b.Encloses B) (hc : c.Encloses C)
    (ha₀ : 0≤a.lo) (hb₀ : 0≤b.lo) (hc₀ : 0≤c.lo) (test : minor d e f a b c=true)
    (x y z : ℝ) :
    0≤quadratic (decode d) (decode e) (decode f) A B C x y z ∧
    (quadratic (decode d) (decode e) (decode f) A B C x y z=0 → x=0 ∧ y=0 ∧ z=0) := by
  simp only [minor,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨di,ei⟩,fi⟩,mi⟩,ti⟩ := test
  have dp : 0<(d:ℝ) := by exact_mod_cast di
  have ep : 0<(e:ℝ) := by exact_mod_cast ei
  have fp : 0<(f:ℝ) := by exact_mod_cast fi
  have ar : 0≤(a.lo:ℝ) := by exact_mod_cast ha₀
  have br : 0≤(b.lo:ℝ) := by exact_mod_cast hb₀
  have cr : 0≤(c.lo:ℝ) := by exact_mod_cast hc₀
  let aa := realScale*A
  let bb := realScale*B
  let cc := realScale*C
  have ⟨al,au⟩ := rawBounds ha
  have ⟨bl,bu⟩ := rawBounds hb
  have ⟨cl,cu⟩ := rawBounds hc
  have asq := mul_le_mul au au (ar.trans al) ((ar.trans al).trans au)
  have bsq := mul_le_mul bu bu (br.trans bl) ((br.trans bl).trans bu)
  have csq := mul_le_mul cu cu (cr.trans cl) ((cr.trans cl).trans cu)
  have prod := mul_le_mul (mul_le_mul al bl br (ar.trans al)) cl cr
    (mul_nonneg (ar.trans al) (br.trans bl))
  have m : (a.hi:ℝ)*a.hi<(d:ℝ)*e := by exact_mod_cast mi
  have t : (d:ℝ)*c.hi*c.hi+(e:ℝ)*b.hi*b.hi+(f:ℝ)*a.hi*a.hi <
      (d:ℝ)*e*f+2*(a.lo:ℝ)*b.lo*c.lo := by exact_mod_cast ti
  have t' : (d:ℝ)*cc*cc+(e:ℝ)*bb*bb+(f:ℝ)*aa*aa <
      (d:ℝ)*e*f+2*aa*bb*cc := by
    dsimp [aa,bb,cc]
    linarith only [t,prod,mul_le_mul_of_nonneg_left asq fp.le,
      mul_le_mul_of_nonneg_left bsq ep.le,mul_le_mul_of_nonneg_left csq dp.le]
  obtain ⟨nn,ze⟩ := sylvester dp (asq.trans_lt m) t' x y z
  have hz : realScale*quadratic (decode d) (decode e) (decode f) A B C x y z =
      quadratic d e f aa bb cc x y z := by
    unfold quadratic decode
    dsimp [aa,bb,cc]
    field_simp [realScale_pos.ne']
  rw [←hz] at nn ze
  exact ⟨nonneg_of_mul_nonneg_right nn realScale_pos,fun h=>ze (by rw [h,mul_zero])⟩

#print axioms minor_sound
end FiniteCover
