import CompactFive

namespace FiveScale
noncomputable section
open SphereFive Filter Topology

def relabel (X : Config) (σ : Equiv.Perm (Fin 5)) : Config :=
  ⟨point X (σ 0), point X (σ 1), point X (σ 2), point X (σ 3), point X (σ 4)⟩

@[simp] theorem point_relabel (X : Config) (σ : Equiv.Perm (Fin 5)) (i : Fin 5) :
    point (relabel X σ) i = point X (σ i) := by fin_cases i <;> rfl

private theorem dot_comm (u v : Vec) : dot u v = dot v u := by simp [dot,mul_comm]

private def term (X : Config) (f : ℝ → ℝ) (i j : Fin 5) :=
  if i=j then 0 else f (dot (point X i) (point X j))

private theorem double_energy (X : Config) (f : ℝ → ℝ) :
    ∑ i, ∑ j, term X f i j = 2*energy f X := by
  simp [Fin.sum_univ_succ, term, point, energy, pairProducts, dot_comm]
  ring

theorem relabel_energy (X : Config) (σ : Equiv.Perm (Fin 5)) (f : ℝ → ℝ) :
    energy f (relabel X σ) = energy f X := by
  have hs (i j : Fin 5) : term (relabel X σ) f i j = term X f (σ i) (σ j) := by simp [term]
  have H : ∑ i, ∑ j, term (relabel X σ) f i j = ∑ i, ∑ j, term X f i j := by
    simp only [hs]
    calc
      _ = ∑ i : Fin 5, ∑ j, term X f (σ i) j :=
        Finset.sum_congr rfl (fun i _ => Equiv.sum_comp σ (term X f (σ i)))
      _ = _ := Equiv.sum_comp σ (fun i : Fin 5 => ∑ j, term X f i j)
  rw [double_energy,double_energy] at H
  linarith

theorem relabel_total (X : Config) (σ : Equiv.Perm (Fin 5)) (q r : Kernel) (p K w : ℝ) :
    total q r p K w (relabel X σ) = total q r p K w X := by simp [total,relabel_energy]

theorem relabel_valid {X : Config} (hX : onSphereDistinct X) (σ : Equiv.Perm (Fin 5)) :
    onSphereDistinct (relabel X σ) := by
  constructor
  · simp [squaredNorms, relabel, unit_point hX]
  · have h (i j : Fin 5) (hij : i≠j) :
        dot (point X (σ i)) (point X (σ j)) < 1 :=
      hX.2 _ (pair_mem (σ.injective.ne hij))
    simp [pairProducts, relabel, h]

#print axioms relabel_energy
#print axioms relabel_valid
end
end FiveScale

