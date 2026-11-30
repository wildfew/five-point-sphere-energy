import FiniteGeometryTaylorSpec
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

namespace FiniteGeometryTaylor
open FiniteCover
noncomputable section

theorem box_eta (b : Box) (h : b.size=4) : b=#[b[0]!,b[1]!,b[2]!,b[3]!] := by
  apply Array.ext (by simpa only [List.length_cons,List.length_nil] using h)
  intro i hi hi'
  have hi4 : i<4 := h ▸ hi
  interval_cases i <;> simp [getElem!_pos,hi]

theorem width_valid (b : Box) (x : Point) (hx : Contains b x) (j : Fin 4) :
    |offset b x j|≤decode (widthInt b j) := by
  let I := b[j.val]!
  let m := (I.lo+I.hi)/2
  have wm : 2*m≤I.lo+I.hi := by dsimp only [m]; omega
  have hcast := decode_mono wm
  have mul2 : decode (2*m)=2*decode m := by unfold decode; push_cast; ring
  rw [mul2,decode_add] at hcast
  have hv := hx.2 j
  change decode I.lo≤x j ∧ x j≤decode I.hi at hv
  change |coordinate x j-decode m|≤decode (I.hi-m)
  have v : coordinate x j=x j := by simp [coordinate,j.isLt]
  rw [v,decode_sub]
  apply abs_le.mpr; constructor <;> linarith only [hv.1,hv.2,hcast]

private theorem ceil_rat (a b : Int) (hb : 0<b) : (a:ℝ)/(b:ℝ)≤(ceilDiv a b:ℝ) := by
  have h := Int.ediv_mul_le (-a) hb.ne'
  apply (div_le_iff₀ (by exact_mod_cast hb : (0:ℝ)<b)).mpr
  unfold ceilDiv
  push_cast
  exact_mod_cast (by linarith only [h] : a ≤ -((-a)/b)*b)

private theorem error_sq (w : Int) :
    (decode w)^2/2 ≤ decode (ceilDiv (w*w) (2*scale)) := by
  have hh := div_le_div_of_nonneg_right (ceil_rat (w*w) (2*scale) (by decide)) realScale_pos.le
  change _≤(ceilDiv (w*w) (2*scale):ℝ)/realScale
  apply le_trans _ hh
  norm_num [decode,realScale,scale]
  ring_nf; exact le_rfl

private theorem error_prod1 (u w : Int) :
    decode u*(decode w)^2/2 ≤ decode (ceilDiv (u*w*w) (2*scale*scale)) := by
  have hh := div_le_div_of_nonneg_right (ceil_rat (u*w*w) (2*scale*scale) (by decide)) realScale_pos.le
  change _≤(ceilDiv (u*w*w) (2*scale*scale):ℝ)/realScale
  apply le_trans _ hh
  norm_num [decode,realScale,scale]
  ring_nf; exact le_rfl

theorem squareError_safe (w : Int) : (decode w)^2/2≤decode (ceilDiv (w*w) (2*scale)) := error_sq w

theorem productError_safe (u du w : Int) :
    decode u*(decode w)^2/2+decode du*decode w ≤
      decode (ceilDiv (u*w*w) (2*scale*scale) + up du w) := by
  rw [decode_add]
  exact add_le_add (error_prod1 _ _) (up_valid _ _)

theorem anchorError_safe (w : Int) : 2*(decode w)^2≤decode (up (2*w) w) := by
  apply le_trans _ (up_valid _ _)
  have hh : decode (2*w)=2*decode w := by unfold decode; push_cast; ring
  rw [hh]; exact le_of_eq (by ring)

end
end FiniteGeometryTaylor

