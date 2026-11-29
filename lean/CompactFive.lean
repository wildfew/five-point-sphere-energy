import GroundUpper
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FinCases

namespace FiveScale
noncomputable section
open SphereFive Filter Topology Real

def point (X : Config) (i : Fin 5) : Vec :=
  match i.val with | 0 => X.a | 1 => X.b | 2 => X.c | 3 => X.d | _ => X.e

def coord (v : Vec) (j : Fin 3) : ℝ :=
  match j.val with | 0 => v.x | 1 => v.y | _ => v.z

def coordinates (X : Config) (i : Fin 5) := coord (point X i)

theorem dot_eq_sum (v w : Vec) : dot v w = ∑ j, coord v j * coord w j := by
  simp [Fin.sum_univ_succ, coord, dot, add_assoc]

theorem unit_point {X : Config} (hv : onSphereDistinct X) (i : Fin 5) :
    dot (point X i) (point X i) = 1 := by
  have h := hv.1
  simp [squaredNorms] at h
  fin_cases i <;> simp [point, h]

theorem pair_mem {X : Config} {i j : Fin 5} (hij : i≠j) :
    dot (point X i) (point X j) ∈ pairProducts X := by
  have hcomm (a b : Vec) : dot a b = dot b a := by simp [dot, mul_comm]
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | solve | simp [point, pairProducts]
    | rw [hcomm]; simp [point,pairProducts]

theorem gaussian_dominated (q : Kernel) {t g : ℝ} (ht : 0≤t) (hg : g<1) :
    exp (t*g) ≤ q.cost t g := by
  cases q with
  | gaussian => exact le_rfl
  | riesz => exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (riesz_log_bounds hg).1 ht)

theorem single_le_energy (q : Kernel) (t : ℝ) {X : Config} {g : ℝ} (hg : g ∈ pairProducts X) :
    q.cost t g ≤ energy (q.cost t) X := by
  apply List.single_le_sum _ _ (List.mem_map.mpr ⟨g,hg,rfl⟩)
  intro _ hv
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
  exact (exp_pos _).le

theorem energy_dominates_gaussian (q : Kernel) {t : ℝ} (ht : 0≤t) {X : Config}
    (hX : onSphereDistinct X) : energy (Kernel.gaussian.cost t) X ≤ energy (q.cost t) X := by
  suffices ∀ l : List ℝ, (∀ g ∈ l, g<1) →
      (l.map (Kernel.gaussian.cost t)).sum ≤ (l.map (q.cost t)).sum from this _ hX.2
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro h
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (gaussian_dominated q (g := a) ht (h a (by simp))) (ih (by
      intro g hg; exact h g (List.mem_cons_of_mem _ hg)))

/-- A common bound on all ten correlations, from a bound on the full two-kernel energy. -/
theorem correlation_bound (q r : Kernel) {p K w B : ℝ} (hK : 0<K) (hw : 0<w)
    {X : Config} (hX : onSphereDistinct X) (hE : total q r p K w X ≤ B)
    {g : ℝ} (hg : g ∈ pairProducts X) : g ≤ log (B/w) / K := by
  have hL := (gaussian_dominated r hK.le (hX.2 g hg)).trans (single_le_energy r K hg)
  have h' : exp (K*g) ≤ B/w := by
    rw [le_div_iff₀ hw]
    have H := mul_le_mul_of_nonneg_left hL hw.le
    unfold total at hE
    linarith [energy_nonneg q p X]
  have := Real.log_le_log (Real.exp_pos _) h'
  rw [Real.log_exp] at this
  exact (le_div_iff₀ hK).mpr (by linarith)

/-- Every bounded-energy sequence admits a convergent subsequence of all fifteen Cartesian
coordinates. Its limiting Gram matrix is a spherical code with nonpositive off-diagonal entries. -/
theorem compact_gram (q r : Kernel) {p K : ℕ → ℝ} {w B : ℝ} (hw : 0<w)
    (hk : Tendsto K atTop atTop) {X : ℕ → Config} (hX : ∀ n, onSphereDistinct (X n))
    (hE : ∀ n, total q r (p n) (K n) w (X n) ≤ B) :
    ∃ W : Fin 5 → Fin 3 → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    (∀ i j, Tendsto (fun n => coordinates (X (φ n)) i j) atTop (𝓝 (W i j))) ∧
    (∀ i, ∑ j, (W i j)^2 = 1) ∧
    ∀ i l, i ≠ l → (∑ j, W i j*W l j) ≤ 0 := by
  let D := Set.univ.pi (fun _ : Fin 5 => Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1))
  have hcompact : IsCompact D := isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  have hin (n : ℕ) : coordinates (X n) ∈ D := by
    intro i _ j _
    have H := unit_point (hX n) i
    let v := point (X n) i
    change v.x*v.x+v.y*v.y+v.z*v.z = 1 at H
    change -1 ≤ coord v j ∧ coord v j ≤ 1
    fin_cases j <;> simp [coord] <;> constructor <;>
      nlinarith [sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]
  obtain ⟨W,_,φ,hφ,hW⟩ := hcompact.tendsto_subseq hin
  have hcoord (i : Fin 5) (j : Fin 3) : Tendsto (fun n => coordinates (X (φ n)) i j)
      atTop (𝓝 (W i j)) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hW i) j
  have hdot (i l : Fin 5) : Tendsto (fun n => dot (point (X (φ n)) i) (point (X (φ n)) l))
      atTop (𝓝 (∑ j, W i j*W l j)) := by
    simp only [dot_eq_sum]
    exact tendsto_finset_sum _ (fun j _ => (hcoord i j).mul (hcoord l j))
  refine ⟨W,φ,hφ,hcoord,?_,?_⟩
  · intro i
    simp only [sq]
    apply tendsto_nhds_unique (hdot i i)
    simpa only [unit_point (hX _) i] using
      (tendsto_const_nhds (f := atTop) (x := (1:ℝ)))
  · intro i l hil
    have H := (hk.comp hφ.tendsto_atTop).const_div_atTop (log (B/w))
    apply le_of_tendsto_of_tendsto (hdot i l) H
    filter_upwards [(hk.comp hφ.tendsto_atTop).eventually_gt_atTop 0] with n hn
    exact correlation_bound q r hn hw (hX _) (hE _) (pair_mem hil)

#print axioms energy_dominates_gaussian
#print axioms compact_gram
end
end FiveScale

