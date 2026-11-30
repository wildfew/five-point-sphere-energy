import FiniteCoverBounds
import FiniteTransverse

namespace FiniteCover
noncomputable section
open FiveRiesz FiniteTransverse

theorem inv_kernel {g : Int} (hg : g<scale) :
    (Iv.mk (scale*scale/(scale-g)) (ceilDiv (scale*scale) (scale-g))).Encloses ((1-decode g)⁻¹) := by
  have hp : 0<scale-g := by omega
  have hr : 0<(scale:ℝ)-(g:ℝ) := by exact_mod_cast hp
  have s := realScale_pos
  have h : (((scale*scale:Int):ℝ)/((scale-g:Int):ℝ))/realScale = (1-decode g)⁻¹ := by
    unfold decode
    change (((scale*scale:Int):ℝ)/((scale-g:Int):ℝ))/(scale:ℝ) = (1-(g:ℝ)/(scale:ℝ))⁻¹
    push_cast
    have hn : (scale:ℝ) ≠ 0 := s.ne'
    field_simp [hn,hr.ne']
  rw [← h]
  exact ⟨div_le_div_of_nonneg_right (floor_real _ _ hp) s.le,
    div_le_div_of_nonneg_right (ceil_real _ _ hp) s.le⟩

/-- The actual mixture and both differentiated potentials lie in the three
integer enclosures returned by the elementary repeated-squaring program. -/
theorem potential_sound {g : Int} (hg : g<scale) :
    (potential g).val.Encloses (mixture (decode g)) ∧
    (potential g).slope.Encloses (slope (decode g)) ∧
    (potential g).curvature.Encloses (curvature (decode g)) := by
  let x := (1-decode g)⁻¹
  let v := Iv.mk (scale*scale/(scale-g)) (ceilDiv (scale*scale) (scale-g))
  let v2 := v.mul v
  let v4 := v2.mul v2
  let v8 := v4.mul v4
  let v16 := v8.mul v8
  let v32 := v16.mul v16
  let a := v8.mul v2
  let b := (v32.mul v32).divNat 3
  have h1 : v.Encloses x := inv_kernel hg
  have h2 : v2.Encloses (x^2) := by simpa [pow_two] using h1.mul h1
  have h4 : v4.Encloses (x^4) := by convert h2.mul h2 using 1 <;> ring
  have h8 : v8.Encloses (x^8) := by convert h4.mul h4 using 1 <;> ring
  have h16 : v16.Encloses (x^16) := by convert h8.mul h8 using 1 <;> ring
  have h32 : v32.Encloses (x^32) := by convert h16.mul h16 using 1 <;> ring
  have h64 : (v32.mul v32).Encloses (x^64) := by convert h32.mul h32 using 1 <;> ring
  have ha : a.Encloses (x^10) := by convert h8.mul h2 using 1 <;> ring
  have hb : b.Encloses (x^64/3) := h64.divNat (n:=3) (by decide)
  refine ⟨?_,?_,?_⟩
  · convert ha.add hb using 1
    simp [mixture,powerKernel,x,one_div]
  · convert ((ha.timesNat 10).add (hb.timesNat 64)).mul h1 using 1
    simp only [slope,x,div_eq_mul_inv,←inv_pow]
    ring
  · convert ((ha.timesNat 110).add (hb.timesNat 4160)).mul h2 using 1
    simp only [curvature,x,div_eq_mul_inv,←inv_pow]
    ring

end
end FiniteCover
#print axioms FiniteCover.potential_sound

