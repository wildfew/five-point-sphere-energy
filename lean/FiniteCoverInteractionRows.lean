import FiniteCoverInteractionBounds

namespace FiniteCover
noncomputable section
open FiniteTransverse FiveRiesz

def poleCost (k g : Iv) := ceilDiv (2*k.hi*max 0 g.hi) (scale+qMin)
def edgeCost (k g : Iv) := ceilDiv (k.hi*max 0 g.hi) (scale+qMin)
def heightGain (um mt : Int) := down (scale-up um um) (potential mt).curvature.lo

theorem pole_interaction {k g : Iv} {um mt : Int} {m h r s q z : ℝ}
    (hm : 0≤m) (hu : m≤decode um) (hn : m^2+h^2=1)
    (hr : r<1) (hmt : mt<scale) (hl : decode mt≤q*s)
    (hk : k.Encloses (slope r)) (hg : g.Encloses s)
    (hq : decode qMin≤q) (hq' : q≤1) (norm : q^2+z^2=1)
    (hp : q*s+h*z<1) (hn' : q*s-h*z<1) :
    2*support r s + decode (heightGain um mt-poleCost k g)*z^2 ≤
      mixture (q*s+h*z)+mixture (q*s-h*z) := by
  have gain := interaction_gain hm hu hn hmt hl (by linarith only [hp,hn'])
  have loss := interaction_loss 2 (by decide) (slope_pos hr).le hk.2 hg.2
  have prev := pole_bound hr hq (decode_nonneg (by decide)) hq' norm hp hn'
  have hg' := mul_le_mul_of_nonneg_right gain (sq_nonneg z)
  have hl' := mul_le_mul_of_nonneg_right loss (sq_nonneg z)
  rw [decode_sub]
  unfold heightGain poleCost
  norm_num only [Int.cast_ofNat] at hl'
  simp only [div_eq_mul_inv] at hl' prev
  linarith only [hg',hl',prev]

theorem edge_interaction {k g : Iv} {r s q p z t : ℝ}
    (hr : r<1) (hk : k.Encloses (slope r)) (hg : g.Encloses s)
    (hq : decode qMin≤q) (hp : decode qMin≤p) (hq' : q≤1) (hp' : p≤1)
    (norm : q^2+z^2=1) (norm' : p^2+t^2=1) (he : q*p*s+z*t<1) :
    support r s + slope r*z*t - decode (edgeCost k g)*(z^2+t^2) ≤ mixture (q*p*s+z*t) := by
  have loss := interaction_loss 1 (by decide) (slope_pos hr).le hk.2 hg.2
  have prev := edge_bound hr (decode_nonneg (by decide)) hq hp hq' hp' norm norm' he
  have hh := mul_le_mul_of_nonneg_right loss (add_nonneg (sq_nonneg z) (sq_nonneg t))
  norm_num only [Int.cast_one,one_mul] at hh
  simp only [div_eq_mul_inv] at hh prev
  unfold edgeCost
  linarith only [hh,prev]

end
end FiniteCover
