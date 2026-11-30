import FiniteGeometryCoverage
import FiniteAngles
import FiniteLocalBasin

namespace FiniteCore
open SphereFive FiniteGeometry FiniteFlatten FiveFiniteLocal FiniteAngles Real
noncomputable section

def inCore {X : Config} (D : RootChart X) : Prop :=
  D.m ∈ CoreX ∧ |D.t|≤0.005 ∧
  D.B∈Set.Icc (0.1979297:ℝ) 0.2079298 ∧ D.C∈Set.Icc (0.1979297:ℝ) 0.2079298

private theorem planar_identity (u t B C : ℝ) :
    planar (2*u^2-1) (poleProfile u t B C) (edgeProfile B C) = angular u t B C := by
  unfold planar
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  change FiveRiesz.mixture (2*u^2-1) +
    (2*FiveRiesz.mixture (-u*cos t)+2*FiveRiesz.mixture (u*sin (t+B))+2*FiveRiesz.mixture (u*sin (C-t))) +
    (FiveRiesz.mixture (-sin B)+FiveRiesz.mixture (-cos (B+C))+FiveRiesz.mixture (-sin C)) = _
  unfold angular
  ring

/-- Every physical configuration represented in the complete core has energy
at least that of rootConfig. Equality fixes all seven parameters. -/
theorem physical_core {X : Config} (hX : onSphereDistinct X) (D : RootChart X) (inbox : inCore D) :
    FivePhysical.total FivePhysical.V rootConfig ≤ FivePhysical.total FivePhysical.V X ∧
    (FivePhysical.total FivePhysical.V X=FivePhysical.total FivePhysical.V rootConfig →
    D.m=rootX ∧ sin D.B=rootY ∧ D.t=0 ∧ D.B=D.C ∧ ∀ i,D.z i=0) := by
  obtain ⟨hu,ht,hB,hC⟩ := inbox
  obtain ⟨U,V⟩ := hu
  have u0 := D.mBound.1
  have ua : D.m≤1/50 := by linarith only [V]
  have π3 := Real.pi_gt_three
  let m := (D.B+D.C)/2
  have hY : sin m∈CoreY := depth_window (by dsimp [m];linarith only [hB.1,hC.1])
                                         (by dsimp [m];linarith only [hB.2,hC.2])
  have minP := core_minimum (x:=D.m) (y:=sin m) ⟨U,V⟩ hY
  rw [P_eq_pairs D.m (sin m)] at minP
  have angles := core_angles (show 16/1000≤D.m by linarith only [U]) ua (show |D.t|≤1/200 by linarith only [ht])
    (B:=D.B) (C:=D.C) ⟨by linarith only [hB.1],by linarith only [hB.2]⟩
    ⟨by linarith only [hC.1],by linarith only [hC.2]⟩
  have within (v : ℝ) (lo : -1≤v) (hi : v≤1) : -(1/50)≤D.m*v ∧ D.m*v≤1/50 := by
    constructor <;> linarith only [mul_le_mul_of_nonneg_left lo u0,mul_le_mul_of_nonneg_left hi u0,ua]
  have pbound (i : Fin 3) : -(1/50)≤poleProfile D.m D.t D.B D.C i ∧ poleProfile D.m D.t D.B D.C i≤1/50 := by
    fin_cases i
    · simpa [poleProfile] using within (-cos D.t) (neg_le_neg (cos_le_one _)) (by linarith only [neg_one_le_cos D.t])
    · exact within _ (neg_one_le_sin _) (sin_le_one _)
    · exact within _ (neg_one_le_sin _) (sin_le_one _)
  have ebound (i : Fin 3) : edgeProfile D.B D.C i≤0 := by
    fin_cases i
    · exact neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi (by linarith only [hB.1]) (by linarith only [π3,hB.2]))
    · exact neg_nonpos.mpr (cos_pos_of_mem_Ioo (by constructor <;> linarith [hB.1,hB.2,hC.1,hC.2])).le
    · exact neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi (by linarith only [hC.1]) (by linarith only [π3,hC.2]))
  have cut (i j : Fin 5) (ne : i≠j) :
      dot (FiveScale.point X (D.order i)) (FiveScale.point X (D.order j)) < 1 :=
    (D.cap _ _ (D.order.injective.ne ne)).trans (by norm_num)
  have hnorm : 9/10≤D.h^2 := by nlinarith only [D.hBound,sq_nonneg (D.h-0.97)]
  have gap := height_gap (2*D.m^2-1) D.h _ _ D.q D.z pbound ebound
    (fun i=>⟨by linarith only [(D.radius i).1],(D.radius i).2⟩) D.unitFace hnorm
    (fun i=>⟨by rw [←D.plus]; exact cut _ _ (by fin_cases i <;> decide),
               by rw [←D.minus]; exact cut _ _ (by fin_cases i <;> decide)⟩)
    (fun i=>by rw [←D.edge]; exact cut _ _ (by fin_cases i <;> decide))
  rw [planar_identity,←D.energy_identity hX] at gap
  have zpos : 0≤ ∑ i,D.z i^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have ep := rootConfig_value.2.1
  constructor
  · linarith only [ep,minP.1,angles.1,gap,zpos]
  · intro eqn
    have eqP : FiveRiesz.pairs D.m (sin m)=P rootX rootY := by linarith only [minP.1,angles.1,gap,zpos,eqn,ep]
    have eqA : angular D.m D.t D.B D.C=FiveRiesz.pairs D.m (sin m) := by linarith only [eqP,angles.1,gap,zpos,eqn,ep]
    obtain ⟨tz,bc⟩ := angles.2 eqA
    obtain ⟨ux,sy⟩ := minP.2.mp eqP
    have hzm : ∑ i,D.z i^2 ≤ 0 := by linarith only [eqA,eqP,gap,ep,eqn]
    refine ⟨ux,?_,tz,bc,?_⟩
    · simpa only [m,←bc,add_self_div_two] using sy
    · intro i
      have zi : D.z i^2 ≤ ∑ j,D.z j^2 := Finset.single_le_sum (f:=fun j=>D.z j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith only [zi,hzm,sq_nonneg (D.z i)]

#print axioms physical_core
end
end FiniteCore
