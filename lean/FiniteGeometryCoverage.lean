import FiniteGeometryChart
import FiniteGeometryAngles
import FiniteFlatten
import RelabelFive

namespace FiniteGeometry
open SphereFive FiveScale FiniteGeometryAngles Real
noncomputable section

/-- Projected pole and cyclic equatorial correlations in the verifier coordinates. -/
def poleProfile (m t B C : ℝ) : Fin 3→ℝ :=
  ![-m*cos t,m*sin (t+B),m*sin (C-t)]

def edgeProfile (B C : ℝ) : Fin 3→ℝ := ![-sin B,-cos (B+C),-sin C]

private theorem polesTrig (m t B C : ℝ) (i : Fin 3) :
    m*cos (directions t B C i) = poleProfile m t B C i := by
  fin_cases i
  · change m*cos (π+t) = -m*cos t
    rw [cos_add,cos_pi,sin_pi]; ring
  · change m*cos (π+t+(π/2+B))=m*sin (t+B)
    rw [show π+t+(π/2+B)=(t+B+π/2)+π by ring,cos_add_pi,cos_add_pi_div_two,neg_neg]
  · change m*cos (π+t-(π/2+C))=m*sin (C-t)
    rw [show π+t-(π/2+C)=π/2-(C-t) by ring,cos_pi_div_two_sub]

private theorem edgesTrig (t B C : ℝ) (i : Fin 3) :
    cos (directions t B C i-directions t B C (i+1)) = edgeProfile B C i := by
  fin_cases i
  · change cos ((π+t)-(π+t+(π/2+B))) = -sin B
    rw [show (π+t)-(π+t+(π/2+B))= -(B+π/2) by ring,cos_neg,cos_add_pi_div_two]
  · change cos ((π+t+(π/2+B))-(π+t-(π/2+C)))= -cos (B+C)
    rw [show (π+t+(π/2+B))-(π+t-(π/2+C))=(B+C)+π by ring,cos_add_pi]
  · change cos ((π+t-(π/2+C))-(π+t))= -sin C
    rw [show (π+t-(π/2+C))-(π+t)= -(C+π/2) by ring,cos_neg,cos_add_pi_div_two]

private def extendFn (f : Fin 3→Fin 3) : Fin 5→Fin 5 :=
  Fin.cases 0 (Fin.cases 1 (fun i => (f i).succ.succ))

private theorem extendCancel {f g : Fin 3→Fin 3} (h : ∀ i, g (f i)=i) (j : Fin 5) :
    extendFn g (extendFn f j)=j := by
  refine Fin.cases (by rfl) (fun j => ?_) j
  refine Fin.cases (by rfl) (fun k => ?_) j
  change (g (f k)).succ.succ=k.succ.succ
  rw [h]

private def extendPerm (p : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 5) :=
  ⟨extendFn p,extendFn p.symm,extendCancel p.symm_apply_apply,extendCancel p.apply_symm_apply⟩

/-- A representation of the original ten unordered interactions in the exact
root region of the exterior subdivision. The three heights remain independent. -/
structure RootChart (X : Config) where
  order : Equiv.Perm (Fin 5)
  m : ℝ
  h : ℝ
  t : ℝ
  B : ℝ
  C : ℝ
  q : Fin 3→ℝ
  z : Fin 3→ℝ
  mBound : 0≤m ∧ m<29/128
  hBound : 97/100<h
  norm : m^2+h^2=1
  tBound : 0≤t ∧ t<13/4
  BBound : -3/16<B ∧ B<7/8
  CBound : -3/16<C ∧ C<7/8
  height : ∀ i, |z i|<29/100
  radius : ∀ i, 957/1000<q i ∧ q i≤1
  unitFace : ∀ i, (q i)^2+(z i)^2=1
  anchor : dot (point X (order 0)) (point X (order 1))=2*m^2-1
  plus : ∀ i : Fin 3, dot (point X (order 0)) (point X (order i.succ.succ))=
      q i*poleProfile m t B C i+h*z i
  minus : ∀ i : Fin 3, dot (point X (order 1)) (point X (order i.succ.succ))=
      q i*poleProfile m t B C i-h*z i
  edge : ∀ i : Fin 3, dot (point X (order i.succ.succ)) (point X (order (i+1).succ.succ))=
      q i*q (i+1)*edgeProfile B C i+z i*z (i+1)
  farthest : ∀ i j : Fin 5, i≠j → 2*m^2-1 ≤ dot (point X i) (point X j)
  cap : ∀ i j : Fin 5, i≠j → dot (point X i) (point X j)<1/20

/-- Unconditional root-box covering for all admissible physical configurations
at or below the strict candidate threshold, including azimuth reflection. -/
theorem rootChart_of_energy {X : Config} (hX : onSphereDistinct X)
    (hE : FivePhysical.total FivePhysical.V X≤8037909621/1000000000) :
    Nonempty (RootChart X) := by
  obtain ⟨D⟩ := polarChart_of_energy hX hE
  obtain ⟨P⟩ := normalise D.θ D.angles D.cosineCap
  let σ := (extendPerm P.order).trans D.order
  let q i := D.r (P.order i)
  let z i := D.z (P.order i)
  have cospole (i : Fin 3) : D.m*cos (D.θ (P.order i))=poleProfile D.m P.t P.B P.C i := by
    rw [P.cosEq]; exact polesTrig _ _ _ _ _
  have cosedge (i : Fin 3) :
      cos (D.θ (P.order i)-D.θ (P.order (i+1)))=edgeProfile P.B P.C i := by
    have h := edgesTrig P.t P.B P.C i
    rw [cos_sub] at h ⊢
    rw [P.cosEq,P.cosEq,P.sinEq,P.sinEq]
    have hs := P.signSq
    calc
      _ = cos (directions P.t P.B P.C i)*cos (directions P.t P.B P.C (i+1))+
        P.sign^2*(sin (directions P.t P.B P.C i)*sin (directions P.t P.B P.C (i+1))) := by ring
      _ = _ := by rw [hs,one_mul]; exact h
  refine ⟨⟨σ,D.m,D.s,P.t,P.B,P.C,q,z,⟨D.mlo,D.mhi⟩,D.slo,D.norms,P.tBound,P.BBound,P.CBound,
    fun i => D.height _,?_,fun i => D.unitFace _,D.poles,?_,?_,?_,D.farthest,correlations_lt hX hE⟩⟩
  · intro i
    have hh := D.unitFace (P.order i)
    exact ⟨D.radius _,by dsimp only [q]; nlinarith only [hh,sq_nonneg (D.z (P.order i)),sq_nonneg (D.r (P.order i)-1)]⟩
  · intro i
    have hh := D.plus (P.order i)
    change _ = D.r (P.order i) * _ + _
    rw [←cospole]
    convert hh using 1 <;> ring
  · intro i
    have hh := D.minus (P.order i)
    change _ = D.r (P.order i) * _ - _
    rw [←cospole]
    convert hh using 1 <;> ring
  · intro i
    have hh := D.face (P.order i) (P.order (i+1))
    rw [cosedge] at hh
    exact hh

private theorem symDot (v w : Vec) : dot v w=dot w v := by simp [dot,mul_comm]

/-- The function denoted full in the transverse estimates equals the physical
squared-distance total of the original, unrotated configuration. -/
theorem RootChart.energy_identity {X : Config} (D : RootChart X) (hX : onSphereDistinct X) :
    FivePhysical.total FivePhysical.V X =
      FiniteFlatten.full (2*D.m^2-1) D.h (poleProfile D.m D.t D.B D.C)
        (edgeProfile D.B D.C) D.q D.z := by
  let v (j : Fin 5) := point X (D.order j)
  let s := poleProfile D.m D.t D.B D.C
  let c := edgeProfile D.B D.C
  let f := FiveRiesz.mixture
  have h := D.anchor
  change dot (v 0) (v 1)=_ at h
  have ap := D.plus (0:Fin 3); have bp := D.plus (1:Fin 3); have cp := D.plus (2:Fin 3)
  have am := D.minus (0:Fin 3); have bm := D.minus (1:Fin 3); have cm := D.minus (2:Fin 3)
  have e := D.edge (0:Fin 3); have e' := D.edge (1:Fin 3); have e'' := D.edge (2:Fin 3)
  change dot (v 0) (v 2)=D.q 0*s 0+D.h*D.z 0 at ap
  change dot (v 0) (v 3)=D.q 1*s 1+D.h*D.z 1 at bp
  change dot (v 0) (v 4)=D.q 2*s 2+D.h*D.z 2 at cp
  change dot (v 1) (v 2)=D.q 0*s 0-D.h*D.z 0 at am
  change dot (v 1) (v 3)=D.q 1*s 1-D.h*D.z 1 at bm
  change dot (v 1) (v 4)=D.q 2*s 2-D.h*D.z 2 at cm
  change dot (v 2) (v 3)=D.q 0*D.q 1*c 0+D.z 0*D.z 1 at e
  change dot (v 3) (v 4)=D.q 1*D.q 2*c 1+D.z 1*D.z 2 at e'
  change dot (v 4) (v 2)=D.q 2*D.q 0*c 2+D.z 2*D.z 0 at e''
  rw [symDot (v 4) (v 2)] at e''
  rw [FivePhysical.total_agrees hX.1,←relabel_energy X D.order f]
  change energy f ⟨v 0,v 1,v 2,v 3,v 4⟩=FiniteFlatten.full _ D.h s c D.q D.z
  simp only [energy,pairProducts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,h,ap,bp,cp,am,bm,cm,e,e',e'',
    FiniteFlatten.full,Fin.sum_univ_succ]
  change _ = f (2*D.m^2-1)+((f (D.q 0*s 0+D.h*D.z 0)+f (D.q 0*s 0-D.h*D.z 0))+
    ((f (D.q 1*s 1+D.h*D.z 1)+f (D.q 1*s 1-D.h*D.z 1))+
     ((f (D.q 2*s 2+D.h*D.z 2)+f (D.q 2*s 2-D.h*D.z 2))+0)))+
    (f (D.q 0*D.q 1*c 0+D.z 0*D.z 1)+
     (f (D.q 1*D.q 2*c 1+D.z 1*D.z 2)+(f (D.q 2*D.q 0*c 2+D.z 2*D.z 0)+0)))
  ring

#print axioms rootChart_of_energy
#print axioms RootChart.energy_identity
end
end FiniteGeometry

