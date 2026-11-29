import ShapeDefs
import SquareOrientation
import GroundLimit

open SphereFive FiveScale FiveSquareFrame FiveTriangle FiveSquareOrientation FiveGround
namespace FiveShapes
noncomputable section

theorem dot_vector (W : Array5) (i j : Fin 5) :
  dot (vector W i) (vector W j) = ∑ k, W i k * W j k := by
  simp [vector,dot,Fin.sum_univ_succ,add_assoc]

private theorem neg_vector (W : Array5) (i j : Fin 5) (h : ∀ k, W i k = -W j k) :
    vector W j = negVec (vector W i) := by
  have H (k) : W j k = -W i k := by rw [h k,neg_neg]
  simp [vector,negVec,H]

private theorem dot_flip (v w : Vec) : dot v w=dot w v := by simp [dot,mul_comm]

private theorem vertex_eq (W : Array5) (j : Fin 3) : vertex (config W) j = vector W j.succ.succ := by
  fin_cases j <;> rfl

theorem classify_normalized {W : Array5} (hu : UnitRows W) (ho : ObtuseRows W)
    (first : ∀ k, W 0 k = -W 1 k)
    (perp : ∀ j : Fin 5, 2≤j.val → (∑ k, W 0 k * W j k)=0)
    (kind : (∀ k, W 2 k = -W 3 k) ∨ ∃ a b c : ℝ, 0<a ∧ 0<b ∧ 0<c ∧ a+b+c=1 ∧
      ∀ k, a*W 2 k+b*W 3 k+c*W 4 k=0) :
    ∃ τ : Equiv.Perm (Fin 5), Tri (W ∘ τ) ∨ AtSquare (config (W ∘ τ)) := by
  have unit (i : Fin 5) : dot (vector W i) (vector W i)=1 := by simpa [dot_vector,sq] using hu i
  have obt (i j : Fin 5) (ne : i≠j) : dot (vector W i) (vector W j) ≤ 0 := by
    simpa [dot_vector] using ho i j ne
  have ort (i : Fin 5) (hi : 2 ≤ i.val) : dot (vector W 0) (vector W i)=0 := by
    rw [dot_vector]; exact perp _ hi
  have H := neg_vector W 0 1 first
  have neg_dot (u v : Vec) : dot (negVec u) v = -dot u v := by unfold dot negVec; ring
  rcases kind with pair|⟨a,b,c,ha,hb,hc,hs,hbar⟩
  · have G := neg_vector W 2 3 pair
    have hce : dot (vector W 2) (vector W 4)=0 := by
      have h := obt 3 4 (by decide)
      rw [G,neg_dot] at h
      exact le_antisymm (obt 2 4 (by decide)) (by linarith)
    have o := atSquare_or_swap (vector W 0) (vector W 1) (vector W 2) (vector W 3) (vector W 4)
      H G (unit _) (unit _) (unit _) (ort 2 (by decide)) (ort 4 (by decide)) hce
    rcases o with good|good
    · exact ⟨Equiv.refl _,Or.inr good⟩
    · refine ⟨Equiv.swap 2 3,Or.inr ?_⟩
      simpa [config,vector,Function.comp_def,Equiv.swap_apply_def] using good
  · refine ⟨Equiv.refl _,Or.inl ?_⟩
    change Tri W
    let f : Fin 3 → ℝ := ![a,b,c]
    have hbary (t : Vec) : ∑ j, f j*dot t (vertex (config W) j)=0 := by
      simp [Fin.sum_univ_succ,f,vertex,config,vector,dot]
      nlinarith only [congrArg (fun q : ℝ => t.x*q) (hbar 0),
        congrArg (fun q : ℝ => t.y*q) (hbar 1),congrArg (fun q : ℝ => t.z*q) (hbar 2)]
    refine ⟨f,?_,?_,fun i => hbary _,?_,?_,unit _,?_,?_⟩
    · intro j; fin_cases j <;> simp [f,ha,hb,hc]
    · simpa [f,Fin.sum_univ_succ,add_assoc] using hs
    · intro j; rw [vertex_eq]; exact unit _
    · intro i j hij
      rw [vertex_eq,vertex_eq]
      apply obt
      simpa using hij
    · change dot (vector W 0) (vector W 1)= -1
      rw [dot_flip,H,neg_dot,unit]
    · intro j
      rw [vertex_eq]
      exact ort _ (by simp)

#print axioms classify_normalized
end
end FiveShapes

