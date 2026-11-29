import SquareFrame
import RelabelFive

open SphereFive FivePointLimitGeometry FiveScale FiveSquareFrame
namespace FiveSquareOrientation
noncomputable section

def negVec (v : Vec) : Vec := ⟨-v.x,-v.y,-v.z⟩
def zeroVec : Vec := ⟨0,0,0⟩

private theorem half_neg (a : Vec) : halfDifference a (negVec a) = a := by
  cases a
  simp [halfDifference,negVec]

private theorem mid_neg (a : Vec) : midpoint a (negVec a) = zeroVec := by
  cases a
  simp [midpoint,negVec,zeroVec]

private theorem flip (a b : Vec) : dot a b = dot b a := by simp [dot,mul_comm]

theorem atSquare_or_swap (A B C D E : Vec) (hB : B = negVec A) (hD : D=negVec C)
    (hA : dot A A=1) (hC : dot C C=1) (hE : dot E E=1)
    (hac : dot A C=0) (hae : dot A E=0) (hce : dot C E=0) :
    AtSquare ⟨A,B,C,D,E⟩ ∨ AtSquare ⟨A,B,D,C,E⟩ := by
  subst B
  subst D
  have hdet : determinant A C=1 := by simp [determinant,hA,hC,hac]
  have hz := gram_cofactors A C E E
  rw [flip E A,flip E C,hae,hce,hE,hdet] at hz
  have sign : dot E (cross A C) = 1 ∨ dot E (cross A C) = -1 := by
    have hh : (dot E (cross A C)-1)*(dot E (cross A C)+1)=0 := by nlinarith only [hz]
    rcases mul_eq_zero.mp hh with ha|hb
    · left; linarith
    · right; linarith
  have oriented (P Q Z : Vec) (pp : dot P P=1) (qq : dot Q Q=1)
      (pq : dot P Q=0) (pz : dot P Z=0) (qz : dot Q Z=0) (n : dot Z (cross P Q)=1) :
      AtSquare ⟨P,negVec P,Q,negVec Q,Z⟩ := by
    constructor <;> simp [S,x,y,z,m,tilt,ca,cb,U,V,u,v,normal,half_neg,mid_neg,
      determinant,transverseA,transverseB,pp,qq,pq,pz,qz,n] <;> simp [dot,zeroVec]
  rcases sign with hn|hn
  · exact Or.inl (oriented A C E hA hC hac hae hce hn)
  · right
    have e : negVec (negVec C)=C := by cases C; simp [negVec]
    have hcc : dot (negVec C) (negVec C) = 1 := by simpa [dot,negVec] using hC
    have hpc : dot A (negVec C)=0 := by unfold dot negVec at *; linarith
    have hcz : dot (negVec C) E=0 := by unfold dot negVec at *; linarith
    have hnc : dot E (cross A (negVec C))=1 := by
      have he : dot E (cross A (negVec C)) = -dot E (cross A C) := by
        unfold dot cross negVec; ring
      linarith
    simpa only [e] using oriented A (negVec C) E hA hcc hpc hae hcz hnc

#print axioms atSquare_or_swap
end
end FiveSquareOrientation

