import FiniteCoverInteractionRows
import FiniteCoverChart
import FiniteGeometryTaylorSpec

namespace FiniteCover
open SphereFive FiniteGeometry FiniteGeometryTaylor FiniteTransverse FiveRiesz
noncomputable section

/-- The height correction used by the seven Taylor rows gives a lower bound
for the ten physical interactions of every chart satisfying its interval data. -/
theorem interaction_total {X : Config} (D : RootChart X) (hX : onSphereDistinct X)
    (terms : Array TaylorTerm)
    (I : Array Iv) (mt z : Array Int) (um : Int) (ts : terms.size=7)
    (wt : ∀ i : Fin 7, terms[i.val]!.wt= ![(1:Int),2,2,2,1,1,1] i)
    (umax : D.m≤decode um)
    (bounds : ∀ i : Fin 7, I[i.val]!.Encloses
      (correlator (coordinate (chartPoint D)) i.val))
    (mtlow : ∀ j : Fin 3, mt[j.val]!<scale ∧ decode mt[j.val]! ≤
      D.q j*poleProfile D.m D.t D.B D.C j)
    (zh : ∀ j : Fin 3, |D.z j|≤decode z[j.val]!) :
    (∑ i : Fin 7, (terms[i.val]!.wt:ℝ) *
      support (decode (reference terms[i.val]!)) (correlator (coordinate (chartPoint D)) i.val)) +
      decode (heightPart potential um I mt z (terms.map (slopeData potential))) ≤
      FivePhysical.total FivePhysical.V X := by
  let v := correlator (coordinate (chartPoint D))
  let r (i : Nat) := decode (reference terms[i]!)
  let S (i : Nat) := support (r i) (v i)
  let K := terms.map (slopeData potential)
  let s := poleProfile D.m D.t D.B D.C
  let c := edgeProfile D.B D.C
  let G (j : Nat) := heightGain um mt[j]!-poleCost K[j+1]! I[j+1]!
  let L (i : Nat) := edgeCost K[i]! I[i]!
  have qr (i : Fin 3) : decode qMin≤D.q i := by
    exact (show decode qMin≤(957/1000:ℝ) by norm_num [decode,realScale,qMin,ratDown,scale]).trans
      (D.radius i).1.le
  have rr (i : Nat) : r i<1 := decode_lt_one (reference_below_scale _)
  have Keq (i : Nat) (hi : i<7) : K[i]! = (potential (reference terms[i]!)).slope := by
    have hh : i<terms.size := by omega
    rw [show K=terms.map (slopeData potential) from rfl,getElem!_pos _ i (by simpa using hh),
      Array.getElem_map,getElem!_pos _ i hh]
    rfl
  have Ke (i : Nat) (hi : i<7) : K[i]!.Encloses (slope (r i)) := by
    rw [Keq i hi]; exact (potential_sound (reference_below_scale _)).2.1
  have Kp (i : Nat) (hi : i<7) : 0≤K[i]!.lo := by
    rw [Keq i hi]; exact (potential_derivative_lo (reference_below_scale _)).1
  have hc := heightCorrection_sound (d:=G 0-L 4-L 5) (e:=G 1-L 4-L 6) (f:=G 2-L 5-L 6)
    (Ke 4 (by decide)) (Ke 5 (by decide)) (Ke 6 (by decide))
    (Kp 4 (by decide)) (Kp 5 (by decide)) (Kp 6 (by decide)) (zh 0) (zh 1) (zh 2)
  change decode (heightPart potential um I mt z K) ≤ _ at hc
  simp only [decode_sub] at hc
  have pole (j : Fin 3) :
      2*S (j.val+1)+decode (G j.val)*(D.z j)^2 ≤
      mixture (D.q j*s j+D.h*D.z j)+mixture (D.q j*s j-D.h*D.z j) := by
    have hv : v (j.val+1)=s j := by fin_cases j <;> rfl
    have hj : j.val+1<7 := by omega
    have dg := bounds ⟨j.val+1,hj⟩
    change I[j.val+1]!.Encloses (v (j.val+1)) at dg
    rw [hv] at dg
    have plus := D.cap _ _ (D.order.injective.ne (show (0:Fin 5)≠j.succ.succ by fin_cases j <;> decide))
    have minus := D.cap _ _ (D.order.injective.ne (show (1:Fin 5)≠j.succ.succ by fin_cases j <;> decide))
    rw [D.plus] at plus
    rw [D.minus] at minus
    dsimp only [S]
    rw [hv]
    exact pole_interaction D.mBound.1 umax D.norm (rr _) (mtlow j).1 (mtlow j).2 (Ke _ hj)
      dg (qr j) (D.radius j).2 (D.unitFace j) (plus.trans (by norm_num)) (minus.trans (by norm_num))
  let edgeId : Fin 3→Nat := ![4,6,5]
  have edge (i : Fin 3) :
      S (edgeId i)+slope (r (edgeId i))*D.z i*D.z (i+1)-
        decode (L (edgeId i))*((D.z i)^2+(D.z (i+1))^2) ≤
      mixture (D.q i*D.q (i+1)*c i+D.z i*D.z (i+1)) := by
    have hv : v (edgeId i)=c i := by fin_cases i <;> rfl
    have hj : edgeId i<7 := by fin_cases i <;> decide
    have dg := bounds ⟨edgeId i,hj⟩
    change I[edgeId i]!.Encloses (v (edgeId i)) at dg
    rw [hv] at dg
    have neq : i.succ.succ≠(i+1).succ.succ := by fin_cases i <;> decide
    have hh := D.cap _ _ (D.order.injective.ne neq)
    rw [D.edge] at hh
    dsimp only [S]
    rw [hv]
    exact edge_interaction (rr _) (Ke _ hj) dg (qr i) (qr _) (D.radius i).2 (D.radius _).2
      (D.unitFace i) (D.unitFace _) (hh.trans (by norm_num))
  have anchor : S 0≤mixture (2*D.m^2-1) := by
    have aa := D.cap _ _ (D.order.injective.ne (show (0:Fin 5)≠1 by decide))
    rw [D.anchor] at aa
    exact tangent (rr 0) (aa.trans (by norm_num))
  have hsum : (∑ i : Fin 7, (terms[i.val]!.wt:ℝ)*S i.val) =
      S 0+2*S 1+2*S 2+2*S 3+S 4+S 5+S 6 := by
    calc
      _ = ∑ i : Fin 7, ((![(1:Int),2,2,2,1,1,1] i):ℝ)*S i.val :=
        Finset.sum_congr rfl (fun i _ => by rw [wt i])
      _ = _ := by
        simp only [Fin.sum_univ_succ,Finset.sum_empty,Finset.univ_eq_empty]
        change ((1:Int):ℝ)*S 0+(((2:Int):ℝ)*S 1+(((2:Int):ℝ)*S 2+(((2:Int):ℝ)*S 3+
          (((1:Int):ℝ)*S 4+(((1:Int):ℝ)*S 5+(((1:Int):ℝ)*S 6+0))))))=_
        norm_num only [Int.cast_one,Int.cast_ofNat]
        ring
  change (∑ i : Fin 7, (terms[i.val]!.wt:ℝ)*S i.val) + decode (heightPart potential um I mt z K) ≤ _
  rw [hsum,D.energy_identity hX]
  unfold FiniteFlatten.full
  simp only [Fin.sum_univ_succ,Finset.sum_empty,Finset.univ_eq_empty]
  change _ ≤ mixture (2*D.m^2-1)+
    ((mixture (D.q 0*s 0+D.h*D.z 0)+mixture (D.q 0*s 0-D.h*D.z 0))+
     ((mixture (D.q 1*s 1+D.h*D.z 1)+mixture (D.q 1*s 1-D.h*D.z 1))+
      ((mixture (D.q 2*s 2+D.h*D.z 2)+mixture (D.q 2*s 2-D.h*D.z 2))+0)))+
    (mixture (D.q 0*D.q 1*c 0+D.z 0*D.z 1)+
     (mixture (D.q 1*D.q 2*c 1+D.z 1*D.z 2)+(mixture (D.q 2*D.q 0*c 2+D.z 2*D.z 0)+0)))
  have p0 := pole 0; have p1 := pole 1; have p2 := pole 2
  have e0 := edge 0; have e1 := edge 1; have e2 := edge 2
  change 2*S 1+decode (G 0)*(D.z 0)^2 ≤ _ at p0
  change 2*S 2+decode (G 1)*(D.z 1)^2 ≤ _ at p1
  change 2*S 3+decode (G 2)*(D.z 2)^2 ≤ _ at p2
  change S 4+slope (r 4)*D.z 0*D.z 1-decode (L 4)*((D.z 0)^2+(D.z 1)^2) ≤
    mixture (D.q 0*D.q 1*c 0+D.z 0*D.z 1) at e0
  change S 6+slope (r 6)*D.z 1*D.z 2-decode (L 6)*((D.z 1)^2+(D.z 2)^2) ≤
    mixture (D.q 1*D.q 2*c 1+D.z 1*D.z 2) at e1
  change S 5+slope (r 5)*D.z 2*D.z 0-decode (L 5)*((D.z 2)^2+(D.z 0)^2) ≤
    mixture (D.q 2*D.q 0*c 2+D.z 2*D.z 0) at e2
  linarith only [anchor,p0,p1,p2,e0,e1,e2,hc]

#print axioms interaction_total
end
end FiniteCover
