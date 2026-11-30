import FiniteCoverLeafGeometry
import FiniteGeometryCoverage

namespace FiniteCover
open SphereFive FiniteGeometry Real
noncomputable section

private theorem radius_numerator {r z : ℝ} {n : Int} (hn : |z|≤decode n)
    (hunit : r^2+z^2=1) : realScale^2-(n:ℝ)^2 ≤ realScale^2*r^2 := by
  have a : |z| * realScale≤(n:ℝ) := (le_div_iff₀ realScale_pos).mp hn
  have b := pow_le_pow_left₀ (mul_nonneg (abs_nonneg z) realScale_pos.le) a 2
  rw [mul_pow,sq_abs] at b
  nlinarith only [b,congrArg (fun t:ℝ=>realScale^2*t) hunit]

/-- Lower endpoint of the product of horizontal radii, including the
two successive floors in the integer square-root test. -/
theorem face_normal_floor {q r z w : ℝ} {a b : Int}
    (qa : 0≤q) (qb : 0≤r) (za : |z|≤decode a) (zb : |w|≤decode b)
    (na : q^2+z^2=1) (nb : r^2+w^2=1)
    (a0 : 0≤a) (a1 : a≤scale) (b0 : 0≤b) (b1 : b≤scale) :
    decode (iSqrt ((scale*scale-a*a)*(scale*scale-b*b)) (2^136)/scale) ≤ q*r := by
  let x := scale*scale-a*a
  let y := scale*scale-b*b
  have radNonneg (v : Int) (lo : 0 ≤ v) (hi : v ≤ scale) : 0 ≤ scale*scale-v*v := by
    exact sub_nonneg.mpr (mul_le_mul hi hi lo (by decide))
  have xx := radNonneg a a0 a1
  have yy := radNonneg b b0 b1
  let n := iSqrt (x*y) (2^136)
  obtain ⟨n₀,n₂⟩ := iSqrt_bounds (mul_nonneg xx yy) (2^136)
  have xn : (0:ℝ)≤(x:ℝ) := by exact_mod_cast xx
  have yn : (0:ℝ)≤(y:ℝ) := by exact_mod_cast yy
  have nn : (n:ℝ)*(n:ℝ) ≤ (x:ℝ)*(y:ℝ) := by exact_mod_cast n₂
  have xb : (x:ℝ)≤realScale^2*q^2 := by
    convert radius_numerator za na using 1 <;> dsimp [x,realScale] <;> push_cast <;> ring
  have yb : (y:ℝ)≤realScale^2*r^2 := by
    convert radius_numerator zb nb using 1 <;> dsimp [y,realScale] <;> push_cast <;> ring
  have product := nn.trans (mul_le_mul xb yb yn (xn.trans xb))
  have npos : (0:ℝ)≤(n:ℝ) := by exact_mod_cast n₀
  have rr : (n:ℝ)≤realScale^2*(q*r) := by
    apply (sq_le_sq₀ npos (by positivity)).mp
    nlinarith only [product]
  change decode (n/scale)≤q*r
  have floor := floor_real n scale (by decide)
  apply (div_le_iff₀ realScale_pos).mpr
  refine floor.trans ?_
  apply (div_le_iff₀ realScale_pos).mpr
  nlinarith only [rr]

private theorem const_cap : (1/20:ℝ) ≤ decode cap := by norm_num [decode,realScale,cap,ratUp,ceilDiv,scale]
private theorem const_radius : decode qMin ≤ (957/1000:ℝ) := by norm_num [decode,realScale,qMin,ratDown,scale]
private theorem const_height : (29/100:ℝ) ≤ decode zMax := by norm_num [decode,realScale,zMax,ratUp,ceilDiv,scale]

/-- The exact physical pole data rule out the cap branch, and justify the
clipped height used in all later leaf tests. -/
theorem pole_gate {X : Config} (D : RootChart X) (i : Fin 3) {l hf : Int}
    (hl : decode l≤poleProfile D.m D.t D.B D.C i) (hfpos : 0<hf) (hh : decode hf≤D.h) :
    let v := min l (down qMin l)
    v≤cap ∧ |D.z i|≤decode (min zMax (ceilDiv ((cap-v)*scale) hf)) := by
  dsimp only
  have hq := D.radius i
  have q0 : 0≤D.q i := by linarith only [hq.1]
  have low := midpoint_lower (const_radius.trans hq.1.le) q0 hq.2 hl
  have hp := D.cap _ _ (D.order.injective.ne (show (0:Fin 5)≠i.succ.succ by fin_cases i <;> decide))
  have hm := D.cap _ _ (D.order.injective.ne (show (1:Fin 5)≠i.succ.succ by fin_cases i <;> decide))
  rw [D.plus] at hp
  rw [D.minus] at hm
  refine ⟨?_,height_bound hfpos low hh (hp.le.trans const_cap) (hm.le.trans const_cap)
    ((D.height i).le.trans const_height)⟩
  have capL : decode (min l (down qMin l))≤decode cap := by linarith only [low,hp,hm,const_cap]
  exact_mod_cast (div_le_div_iff_of_pos_right realScale_pos).mp capL

/-- Both correlation gates for one cyclic face edge, in decoder units. -/
theorem face_gate {X : Config} (D : RootChart X) (i : Fin 3) {g : Iv} {a b u : Int}
    (hg : g.Encloses (edgeProfile D.B D.C i))
    (za : |D.z i|≤decode a) (zb : |D.z (i+1)|≤decode b)
    (a0 : 0≤a) (a1 : a≤scale) (b0 : 0≤b) (b1 : b≤scale)
    (um : 0≤decode u) (um' : decode u≤D.m) :
    let qp := iSqrt ((scale*scale-a*a)*(scale*scale-b*b)) (2^136)/scale
    2*down u u-scale ≤ max g.hi (up qp g.hi)+up a b ∧
    min g.lo (down qp g.lo)-up a b ≤ cap := by
  dsimp only
  have rr (j : Fin 3) : 0≤D.q j := by linarith only [(D.radius j).1]
  have allowed := face_normal_floor (rr i) (rr (i+1)) za zb (D.unitFace i) (D.unitFace (i+1)) a0 a1 b0 b1
  have dz : |D.z i*D.z (i+1)|≤decode (up a b) := by
    rw [abs_mul]
    exact (mul_le_mul za zb (abs_nonneg _) ((abs_nonneg _).trans za)).trans (up_valid ..)
  have bounds := face_bounds hg.1 hg.2 (mul_nonneg (rr i) (rr _)) allowed
    ((mul_le_mul (D.radius i).2 (D.radius (i+1)).2 (rr _) (by norm_num)).trans_eq (one_mul 1)) dz
  have neq : i.succ.succ≠(i+1).succ.succ := by fin_cases i <;> decide
  have actual := D.farthest _ _ (D.order.injective.ne neq)
  have cap' := D.cap _ _ (D.order.injective.ne neq)
  rw [D.edge] at actual cap'
  have uu := (down_valid u u).trans (mul_le_mul um' um' um (um.trans um'))
  have de : decode (2*down u u-scale)=2*decode (down u u)-1 := by
    rw [two_mul,decode_sub,decode_add,decode_one,two_mul]
  have l : decode (2*down u u-scale)≤decode (max g.hi (up (iSqrt ((scale*scale-a*a)*(scale*scale-b*b)) (2^136)/scale) g.hi)+up a b) := by
    rw [de]
    exact (show 2*decode (down u u)-1≤2*D.m^2-1 by nlinarith only [uu]).trans (actual.trans bounds.2)
  have r := bounds.1.trans (cap'.le.trans const_cap)
  constructor
  · exact_mod_cast (div_le_div_iff_of_pos_right realScale_pos).mp l
  · exact_mod_cast (div_le_div_iff_of_pos_right realScale_pos).mp r

#print axioms pole_gate
#print axioms face_gate
end
end FiniteCover
