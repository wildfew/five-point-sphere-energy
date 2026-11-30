import FiniteCoverInteraction
import FiniteCoverPhysicalGeometry

namespace FiniteCover
open SphereFive FiniteGeometry FiniteGeometryTaylor
noncomputable section

/-- All three lower pole arguments and clipped height caps in the executable leaf. -/
theorem pole_data_rows {X : Config} (D : RootChart X) (I : Array Iv) {hf : Int}
    (hfpos : 0<hf) (hh : decode hf≤D.h)
    (bounds : ∀ i : Fin 7, I[i.val]!.Encloses
      (correlator (coordinate (chartPoint D)) i.val)) (j : Fin 3) :
    (poleMins I)[j.val]!≤cap ∧
    decode (poleMins I)[j.val]! ≤ D.q j*poleProfile D.m D.t D.B D.C j ∧
    |D.z j|≤decode (heightMaxima (poleMins I) hf)[j.val]! := by
  let l := I[j.val+1]!.lo
  have meq : (poleMins I)[j.val]! = min l (down qMin l) := by fin_cases j <;> rfl
  have zeq : (heightMaxima (poleMins I) hf)[j.val]! =
      min zMax (ceilDiv ((cap-(poleMins I)[j.val]!)*scale) hf) := by fin_cases j <;> rfl
  have harg : decode l ≤ poleProfile D.m D.t D.B D.C j := by
    have h := (bounds ⟨j.val+1,by omega⟩).1
    fin_cases j <;> exact h
  have qq := D.radius j
  have qr : decode qMin≤D.q j :=
    (show decode qMin≤(957/1000:ℝ) by norm_num [decode,realScale,qMin,ratDown,scale]).trans qq.1.le
  have midpoint := midpoint_lower qr (by linarith only [qq.1]) qq.2 harg
  have gate := pole_gate D j harg hfpos hh
  rw [zeq,meq]
  exact ⟨gate.1,midpoint,gate.2⟩

#print axioms pole_data_rows
end
end FiniteCover
