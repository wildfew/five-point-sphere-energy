import FiniteCoverPhysicalGeometry
import FiniteCoverChart
import FiniteGeometryTaylorSpec

namespace FiniteCover
open SphereFive FiniteGeometry FiniteGeometryTaylor
noncomputable section

private def cut (g : Iv) (a b far : Int) : Bool :=
  let qp := iSqrt ((scale*scale-a*a)*(scale*scale-b*b)) (2^136)/scale
  max g.hi (up qp g.hi)+up a b<far || cap<min g.lo (down qp g.lo)-up a b

private theorem cut_comm (g : Iv) (a b far : Int) : cut g a b far=cut g b a far := by
  unfold cut
  rw [mul_comm (scale*scale-a*a) (scale*scale-b*b)]
  simp only [up,mul_comm a b]

private theorem no_cut {X : Config} (D : RootChart X) (i : Fin 3)
    {g : Iv} {a b u : Int} (hg : g.Encloses (edgeProfile D.B D.C i))
    (za : |D.z i|≤decode a) (zb : |D.z (i+1)|≤decode b)
    (a0 : 0≤a) (a1 : a≤scale) (b0 : 0≤b) (b1 : b≤scale)
    (um : 0≤decode u) (um' : decode u≤D.m) : cut g a b (2*down u u-scale)=false := by
  obtain ⟨hl,hh⟩ := face_gate D i hg za zb a0 a1 b0 b1 um um'
  unfold cut
  exact Bool.or_eq_false_iff.mpr ⟨decide_eq_false (not_lt.mpr hl),
    decide_eq_false (not_lt.mpr hh)⟩

theorem face_cuts_false {X : Config} (D : RootChart X) (I : Array Iv) (z : Array Int)
    (u : Int) (h0 : 0≤decode u) (hu : decode u≤D.m)
    (hI : ∀ i : Fin 7, I[i.val]!.Encloses (correlator (coordinate (chartPoint D)) i.val))
    (zh : ∀ j : Fin 3, |D.z j|≤decode (z[j.val]!))
    (zlim : ∀ j : Fin 3, 0≤z[j.val]! ∧ z[j.val]!≤scale) :
    let far := 2*down u u-scale
    (faceCut I z far 0 || faceCut I z far 1 || faceCut I z far 2)=false := by
  let far := 2*down u u-scale
  have ha : cut I[4]! z[0]! z[1]! far=false := no_cut D 0 (hI 4) (zh 0) (zh 1)
    (zlim 0).1 (zlim 0).2 (zlim 1).1 (zlim 1).2 h0 hu
  have hb : cut I[5]! z[0]! z[2]! far=false := by
    rw [cut_comm]
    exact no_cut D 2 (hI 5) (zh 2) (zh 0) (zlim 2).1 (zlim 2).2 (zlim 0).1 (zlim 0).2 h0 hu
  have hc : cut I[6]! z[1]! z[2]! far=false := no_cut D 1 (hI 6) (zh 1) (zh 2)
    (zlim 1).1 (zlim 1).2 (zlim 2).1 (zlim 2).2 h0 hu
  change (cut I[4]! z[0]! z[1]! far || cut I[5]! z[0]! z[2]! far || cut I[6]! z[1]! z[2]! far)=false
  rw [ha,hb,hc]
  rfl

end
end FiniteCover
#print axioms FiniteCover.face_cuts_false

