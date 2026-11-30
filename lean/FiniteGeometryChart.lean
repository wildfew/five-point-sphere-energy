import FiniteGeometry
import FiniteGeometryFrame
import Mathlib.Data.Fin.VecNotation

namespace FiniteGeometry
open SphereFive FiveScale FiniteGeometryFrame Real
noncomputable section

private theorem swapPoles (i j : Fin 5) (hij : i≠j) :
    ∃ σ : Equiv.Perm (Fin 5), σ 0=i ∧ σ 1=j := by
  classical
  let τ := Equiv.swap (0:Fin 5) i
  let k := τ.symm j
  have hτ : τ 0=i := by simp [τ]
  have hk : k≠0 := by
    intro e
    have hh := congrArg τ e
    change τ (τ.symm j)=τ 0 at hh
    rw [τ.apply_symm_apply,hτ] at hh
    exact hij hh.symm
  refine ⟨(Equiv.swap 1 k).trans τ,?_,?_⟩
  · change τ ((Equiv.swap 1 k) 0)=i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 5)≠1) hk.symm,hτ]
  · change τ ((Equiv.swap 1 k) 1)=j
    rw [Equiv.swap_apply_left]; exact τ.apply_symm_apply j

/-- Exact seven-parameter Gram representation of all ten links, with the
quantitative latitude and projected-angle restrictions derived from energy. -/
structure PolarChart (X : Config) where
  order : Equiv.Perm (Fin 5)
  m : ℝ
  s : ℝ
  z : Fin 3 → ℝ
  r : Fin 3 → ℝ
  θ : Fin 3 → ℝ
  mlo : 0≤m
  mhi : m<29/128
  slo : 97/100<s
  norms : m^2+s^2=1
  height : ∀ i, |z i|<29/100
  radius : ∀ i, 957/1000<r i
  unitFace : ∀ i, (r i)^2+(z i)^2=1
  angles : ∀ i, 0≤θ i ∧ θ i≤2*π
  poles : dot (point X (order 0)) (point X (order 1))=2*m^2-1
  plus : ∀ i : Fin 3, dot (point X (order 0)) (point X (order i.succ.succ))=
    m*r i*cos (θ i)+s*z i
  minus : ∀ i : Fin 3, dot (point X (order 1)) (point X (order i.succ.succ))=
    m*r i*cos (θ i)-s*z i
  face : ∀ i j : Fin 3, dot (point X (order i.succ.succ)) (point X (order j.succ.succ))=
    r i*r j*cos (θ i-θ j)+z i*z j
  cosineCap : ∀ i j : Fin 3, i≠j → cos (θ i-θ j)<147/1000
  farthest : ∀ i j : Fin 5, i≠j → 2*m^2-1≤dot (point X i) (point X j)

private theorem reflDot (a b : Vec) : dot a b=dot b a := by simp [dot,mul_comm]

theorem polarChart_of_energy {X : Config} (hX : onSphereDistinct X)
    (hE : FivePhysical.total FivePhysical.V X ≤ 8037909621/1000000000) :
    Nonempty (PolarChart X) := by
  classical
  obtain ⟨a,b,hab,hg,hfar⟩ := longest_chord hX hE
  obtain ⟨σ,hσa,hσb⟩ := swapPoles a b hab
  let A := point X a
  let B := point X b
  let Y (i : Fin 3) := point X (σ i.succ.succ)
  have cap := correlations_lt hX hE
  obtain ⟨m,s,F,hm,hmu,hs,hu,hplus,hminus⟩ :=
    pole_frame (A:=A) (B:=B) (unit_point hX _) (unit_point hX _) hg
  have hA (i : Fin 3) : σ i.succ.succ≠a := by
    rw [←hσa]; exact σ.injective.ne (by simp)
  have hB (i : Fin 3) : σ i.succ.succ≠b := by
    rw [←hσb]; exact σ.injective.ne (by intro h; have hh:=congrArg Fin.val h; simp at hh)
  let z (i : Fin 3) := dot (Y i) F.normal
  let r (i : Fin 3) := sqrt (1-(z i)^2)
  have existsAngle (i : Fin 3) :
      ∃ θ : ℝ, 0≤θ ∧ θ≤2*π ∧ |z i|<29/100 ∧ 957/1000<r i ∧
        (r i)^2+(z i)^2=1 ∧ dot (Y i) F.axial=r i*cos θ ∧ dot (Y i) F.side=r i*sin θ := by
    exact equatorial_chart F (Y i) hm hmu hs (unit_point hX _)
      ((hplus _).symm.trans_lt (cap _ _ (hA i))) ((hminus _).symm.trans_lt (cap _ _ (hB i)))
  choose θ hd₀ hd₁ hz hr hur hcos hsin using existsAngle
  have faces (i j : Fin 3) : dot (Y i) (Y j)=r i*r j*cos (θ i-θ j)+z i*z j := by
    rw [F.parseval (Y i) (Y j),hcos,hcos,hsin,hsin,Real.cos_sub]
    change _+z i*z j=_
    ring
  have bound (i j : Fin 3) (hij : i≠j) : cos (θ i-θ j)<147/1000 := by
    have hactual := cap _ _ (σ.injective.ne (show i.succ.succ≠j.succ.succ by simpa using hij))
    change dot (Y i) (Y j)<1/20 at hactual
    rw [faces] at hactual
    have hab' := mul_le_mul (hz i).le (hz j).le (abs_nonneg _) (by norm_num : (0:ℝ)≤29/100)
    rw [←abs_mul] at hab'
    have lower := (abs_le.mp hab').1
    have rpos (k : Fin 3) : 0<r k := by linarith only [hr k]
    have rr := mul_le_mul (hr i).le (hr j).le (by norm_num : (0:ℝ)≤957/1000) (rpos i).le
    by_contra! h
    have hbig := mul_le_mul rr h (by norm_num : (0:ℝ)≤147/1000) (mul_pos (rpos i) (rpos j)).le
    linarith only [lower,hbig,hactual]
  -- The scalar m is fixed by both norms of the antipodal decomposition.
  have aa := hplus A
  have ab := hminus A
  have ba := hplus B
  have bb := hminus B
  have sumEq (p : Vec) : dot p A+dot p B = 2*m*dot p F.axial := by
    linarith only [hplus p,hminus p]
  have dir : dot F.axial A=m ∧ dot F.axial B=m := by
    obtain ⟨u,v⟩ := And.intro (hplus F.axial) (hminus F.axial)
    rw [F.unitA,F.orth] at u v
    constructor <;> linarith only [u,v]
  have dots : dot A B=2*m^2-1 := by
    have hh := sumEq A
    rw [show dot A A=1 from unit_point hX a,reflDot A F.axial,dir.1] at hh
    linarith only [hh]
  refine ⟨⟨σ,m,s,z,r,θ,hm,hmu,hs,hu,hz,hr,hur,fun i=>⟨hd₀ i,hd₁ i⟩,
    ?_,?_,?_,faces,bound,?_⟩⟩
  · rw [hσa,hσb]; exact dots
  · intro i
    rw [hσa,reflDot]
    change dot (Y i) A=_
    rw [hplus,hcos]; change _+s*z i=_; ring
  · intro i
    rw [hσb,reflDot]
    change dot (Y i) B=_
    rw [hminus,hcos]; change _-s*z i=_; ring
  · intro i j hij
    rw [←dots]; exact hfar _ _ hij

#print axioms polarChart_of_energy
end
end FiniteGeometry

