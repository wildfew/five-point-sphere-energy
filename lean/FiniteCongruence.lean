import FiniteCore

namespace FiniteCore
open SphereFive FiveScale FiveFiniteLocal FiniteGeometry Real
noncomputable section

/-- Congruence of the unlabeled point sets, expressed by their full Gram matrices. -/
def GramCongruent (X Y : Config) := ∃ σ : Equiv.Perm (Fin 5), ∀ i j : Fin 5,
    dot (point X (σ i)) (point X (σ j)) = dot (point Y i) (point Y j)

private theorem symmDot (p q : Vec) : dot p q=dot q p := by simp [dot,mul_comm]

private def orderRoot : Equiv.Perm (Fin 5) := (Equiv.swap 0 1).trans (Equiv.swap 0 2)

private theorem root_entries :
    pairProducts (relabel rootConfig orderRoot) =
      [2*rootX^2-1,-rootX,rootX*rootY,rootX*rootY,-rootX,rootX*rootY,rootX*rootY,
        -rootY,-rootY,2*rootY^2-1] := by
  have hx := (FiveFiniteLocal.root_in_core).1
  have hy := (FiveFiniteLocal.root_in_core).2
  obtain ⟨xl,xu⟩ := hx
  obtain ⟨yl,yu⟩ := hy
  have ax := Real.sq_sqrt (show 0≤1-(-rootX)^2 by nlinarith only [xl,xu,mul_nonneg (show 0≤1-rootX by linarith only [xu]) (show 0≤1+rootX by linarith only [xl])])
  have ay := Real.sq_sqrt (show 0≤1-(-rootY)^2 by nlinarith only [yl,yu,mul_nonneg (show 0≤1-rootY by linarith only [yu]) (show 0≤1+rootY by linarith only [yl])])
  change pairProducts ⟨rootConfig.b,rootConfig.c,rootConfig.a,rootConfig.d,rootConfig.e⟩=_
  simp [pairProducts,rootConfig,latitudes,dot,←sq] at ax ay ⊢
  <;> repeat' constructor
  all_goals nlinarith only [ax,ay]

theorem core_congruent {X : Config} (hX : onSphereDistinct X) (D : RootChart X) (hb : inCore D)
    (eqn : FivePhysical.total FivePhysical.V X=FivePhysical.total FivePhysical.V rootConfig) :
    GramCongruent X rootConfig := by
  obtain ⟨ux,sy,tz,bc,hz⟩ := (physical_core hX D hb).2 eqn
  have qr (i : Fin 3) : D.q i=1 := by
    have hh := D.unitFace i
    rw [hz] at hh
    rcases D.radius i with ⟨hq,_⟩
    have prod : (D.q i-1)*(D.q i+1)=0 := by nlinarith only [hh]
    rcases mul_eq_zero.mp prod with ok|bad
    · linarith only [ok]
    · linarith only [bad,hq]
  have sy' : sin D.C=rootY := by simpa [←bc] using sy
  have opp : -cos (D.B+D.C)=2*rootY^2-1 := by
    rw [←bc,←two_mul,cos_two_mul]
    nlinarith only [sin_sq_add_cos_sq D.B,congrArg (fun z:ℝ=> z^2) sy]
  have valp {i : Fin 3} : poleProfile D.m D.t D.B D.C i = (![-rootX,rootX*rootY,rootX*rootY] : Fin 3 → ℝ) i := by
    fin_cases i <;> simp [poleProfile,tz,ux,sy,sy']
  have vale {i : Fin 3} : edgeProfile D.B D.C i = (![-rootY,2*rootY^2-1,-rootY] : Fin 3 → ℝ) i := by
    fin_cases i <;> simp [edgeProfile,sy,sy',opp]
  let L := relabel X D.order
  let R := relabel rootConfig orderRoot
  have pairEq : pairProducts L=pairProducts R := by
    rw [show pairProducts R=_ from root_entries]
    have first := D.anchor
    rw [ux] at first
    have pp (i : Fin 3) := D.plus i
    have pm (i : Fin 3) := D.minus i
    have pe (i : Fin 3) := D.edge i
    simp only [qr,hz,valp,vale,one_mul,mul_zero,add_zero,sub_zero] at pp pm pe
    have e20 := pe (2:Fin 3)
    rw [symmDot] at e20
    simp only [L,relabel,pairProducts,List.cons.injEq, and_true]
    exact ⟨first,pp 0,pp 1,pp 2,pm 0,pm 1,pm 2,pe 0,e20,pe 1⟩
  have lV := relabel_valid hX D.order
  have rV := relabel_valid rootConfig_value.1 orderRoot
  have gram (i j : Fin 5) : dot (point L i) (point L j)=dot (point R i) (point R j) := by
    by_cases h : i=j
    · subst j; rw [unit_point lV,unit_point rV]
    · simp only [pairProducts,List.cons.injEq,and_true] at pairEq
      rcases pairEq with ⟨h01,h02,h03,h04,h12,h13,h14,h23,h24,h34⟩
      fin_cases i <;> fin_cases j <;> first | exact False.elim (h rfl) | assumption |
        solve | rw [symmDot (point L _) _,symmDot (point R _) _]; assumption
  refine ⟨orderRoot.symm.trans D.order,?_⟩
  intro i j
  have k := gram (orderRoot.symm i) (orderRoot.symm j)
  simpa only [L,R,point_relabel,Equiv.apply_symm_apply,Equiv.trans_apply] using k

#print axioms core_congruent
end
end FiniteCore
