import GeometryLimitClassification
import CompactFive
import PhysicalPotential

/-! Radon bounds for the actual five-point configuration and its longest chord. -/
namespace FiniteGeometry
open GeometryLimitClassification
noncomputable section

private def lin (P : Finset (Fin 5)) (w : Fin 5 → ℝ) (X : Points) : V3 :=
  fun k => ∑ i ∈ P, w i * X i k

private theorem dotLin (x : V3) (P : Finset (Fin 5)) (w : Fin 5 → ℝ) (X : Points) :
    dot x (lin P w X) = ∑ i ∈ P, w i * dot x (X i) := by
  classical
  unfold dot lin
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  ext i
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem flip (u v : V3) : dot u v=dot v u := by simp [dot,mul_comm]

private theorem smallSide (X : Points) {G : ℝ} (hG : G≤1)
    (hu : ∀ i, dot (X i) (X i)=1) (hg : ∀ i j, i≠j → dot (X i) (X j)<G)
    {P N : Finset (Fin 5)} {v w : Fin 5 → ℝ} (hdis : Disjoint P N)
    (hp : P.Nonempty) (hn : N.Nonempty) (hpc : P.card≤2)
    (hv : ∀ i∈P, (0:ℝ)<v i) (hw : ∀ i∈N, (0:ℝ)<w i)
    (mass : ∑ i∈P, v i = ∑ i∈N, w i) (eqv : lin P v X=lin N w X) :
    ∃ i j : Fin 5, i≠j ∧ dot (X i) (X j)<2*G-1 := by
  classical
  let M := ∑ i∈P, v i
  let W := lin P v X
  have hM : 0<M := Finset.sum_pos hv hp
  have row (i : Fin 5) (hi : i∈P) : dot (X i) W < M*G := by
    change dot (X i) (lin P v X)<_
    rw [eqv,dotLin]
    calc
      _ < ∑ j∈N, w j*G := Finset.sum_lt_sum_of_nonempty hn (fun j hj =>
        mul_lt_mul_of_pos_left (hg i j (fun e => Finset.disjoint_left.mp hdis hi (e ▸ hj))) (hw j hj))
      _ = M*G := by rw [←Finset.sum_mul,←mass]
  have norm : dot W W < M^2*G := by
    have ex := dotLin W P v X
    change dot W W = _ at ex
    rw [ex]
    calc
      _ < ∑ i∈P, v i*(M*G) := Finset.sum_lt_sum_of_nonempty hp (fun i hi =>
        mul_lt_mul_of_pos_left (by simpa only [flip W (X i)] using row i hi) (hv i hi))
      _ = M^2*G := by rw [←Finset.sum_mul]; change M*(M*G) = _; ring
  have pos := Finset.card_pos.mpr hp
  rcases (show P.card=1 ∨ P.card=2 by omega) with h₁|h₂
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h₁
    have wm : M=v i := by simp [M,hi]
    have wx : W=fun k => v i*X i k := by ext k; simp [W,lin,hi]
    have nn : dot W W=(v i)^2*dot (X i) (X i) := by
      rw [wx]; unfold dot; rw [Finset.mul_sum]; apply Finset.sum_congr rfl
      intro k _; ring
    rw [nn,hu,←wm,mul_one] at norm
    have contra := mul_le_mul_of_nonneg_left hG (sq_nonneg M)
    rw [mul_one] at contra
    exact False.elim ((not_lt_of_ge contra) norm)
  · obtain ⟨i,j,hij,hi⟩ := Finset.card_eq_two.mp h₂
    let a := v i
    let b := v j
    let g := dot (X i) (X j)
    have hm : M=a+b := by simp [M,hi,hij,a,b]
    have wx (k) : W k=a*X i k+b*X j k := by simp [W,lin,hi,hij,a,b]
    have nn : dot W W= a^2*dot (X i) (X i)+b^2*dot (X j) (X j)+
        2*a*b*dot (X i) (X j) := by
      unfold dot
      simp only [wx,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hu,hu,mul_one,mul_one] at nn
    have hgg : g≤1 := (hg i j hij).le.trans hG
    have hrem := mul_nonneg (sq_nonneg (a-b)) (sub_nonneg.mpr hgg)
    have bound : M^2*(1+g) ≤ 2*dot W W := by
      rw [hm,nn]; change _ ≤ 2*(a^2+b^2+2*a*b*g)
      linarith only [hrem]
    have hscaled : M^2*(1+g) < M^2*(2*G) := by linarith only [bound,norm]
    have := (mul_lt_mul_iff_right₀ (sq_pos_of_pos hM)).mp hscaled
    exact ⟨i,j,hij,by linarith only [this]⟩

private def augmented (X : Points) (i : Fin 5) : Fin 4 → ℝ := Fin.cons 1 (X i)

/-- For five unit rows in three dimensions with every off-diagonal correlation
strictly below G≤1, some chord has squared midpoint norm strictly below G. -/
theorem radon_pair (X : Points) {G : ℝ} (hG : G≤1)
    (hu : ∀ i, dot (X i) (X i)=1) (hg : ∀ i j, i≠j → dot (X i) (X j)<G) :
    ∃ i j : Fin 5, i≠j ∧ dot (X i) (X j)<2*G-1 := by
  classical
  have hd : ¬LinearIndependent ℝ (augmented X) := by
    intro h
    have hh := LinearIndependent.fintype_card_le_finrank h
    have dim : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
    rw [dim] at hh; norm_num at hh
  obtain ⟨f,hf,k₀,hk₀⟩ := Fintype.not_linearIndependent_iff.mp hd
  have total := congrFun hf 0
  have coord (k : Fin 3) := congrFun hf (Fin.succ k)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,augmented,Fin.cons_zero,Fin.cons_succ,
    Pi.zero_apply,mul_one] at total coord
  let P := Finset.univ.filter (fun i => 0<f i)
  let N := Finset.univ.filter (fun i => f i<0)
  have hdis : Disjoint P N := Finset.disjoint_filter.mpr (fun _ _ h₁ h₂ => (not_lt_of_gt h₁) h₂)
  have hp (i) (hi : i∈P) : 0<f i := (Finset.mem_filter.mp hi).2
  have hn (i) (hi : i∈N) : 0< -f i := neg_pos.mpr (Finset.mem_filter.mp hi).2
  have split (g : Fin 5 → ℝ) : (∑ i∈P, f i*g i) - (∑ i∈N, (-f i)*g i)=∑ i, f i*g i := by
    simp only [P,N,Finset.sum_filter,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy (f i) 0 with h|h|h
    · simp [h,not_lt_of_gt h]
    · simp [h]
    · simp [h,not_lt_of_gt h]
  have mass : ∑ i∈P, f i=∑ i∈N, -f i :=
    sub_eq_zero.mp (by simpa [total] using split (fun _ => 1))
  have shared : lin P f X = lin N (fun i => -f i) X := by
    ext j
    exact sub_eq_zero.mp ((split (fun i => X i j)).trans (coord j))
  have both (g : Fin 5 → ℝ) (hz : ∑ i, g i=0) (hne : g k₀≠0) : ∃ i,0<g i := by
    by_contra! hh
    have h := Finset.single_le_sum (f:=fun i => -g i)
      (fun i _ => neg_nonneg.mpr (hh i)) (Finset.mem_univ k₀)
    rw [Finset.sum_neg_distrib,hz,neg_zero] at h
    exact hne (by linarith only [h,hh k₀])
  obtain ⟨ip,hip⟩ := both f total hk₀
  obtain ⟨im,him⟩ := both (fun i => -f i) (by rw [Finset.sum_neg_distrib,total,neg_zero]) (neg_ne_zero.mpr hk₀)
  have hp' : P.Nonempty := ⟨ip,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hip⟩⟩
  have hn' : N.Nonempty := ⟨im,Finset.mem_filter.mpr ⟨Finset.mem_univ _,neg_pos.mp him⟩⟩
  have cards : P.card+N.card≤5 := by
    rw [←Finset.card_union_of_disjoint hdis]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans (by decide)
  by_cases h : P.card≤2
  · exact smallSide X hG hu hg hdis hp' hn' h hp hn mass shared
  · exact smallSide X hG hu hg hdis.symm hn' hp' (by omega) hn hp mass.symm shared.symm

open SphereFive FiveScale

theorem correlations_lt {X : Config} (hX : onSphereDistinct X)
    (hE : FivePhysical.total FivePhysical.V X ≤ 8037909621/1000000000) :
    ∀ i j : Fin 5, i≠j → SphereFive.dot (point X i) (point X j)<1/20 := by
  intro i j hij
  let g := SphereFive.dot (point X i) (point X j)
  have hm : g∈pairProducts X := pair_mem hij
  have hlt := hX.2 g hm
  have one : FiveRiesz.mixture g ≤ energy FiveRiesz.mixture X := by
    apply List.single_le_sum _ _ (List.mem_map.mpr ⟨g,hm,rfl⟩)
    intro y hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    have hd : 0 < 1-v := sub_pos.mpr (hX.2 v hv)
    unfold FiveRiesz.mixture FiveRiesz.powerKernel
    positivity
  rw [FivePhysical.total_agrees hX.1] at hE
  change _ ≤ energy FiveRiesz.mixture X at one
  change g<1/20
  by_contra! bad
  have mono (n : ℕ) : FiveRiesz.powerKernel n (1-(1/20:ℝ)) ≤ FiveRiesz.powerKernel n (1-g) := by
    apply one_div_le_one_div_of_le (pow_pos (sub_pos.mpr hlt) _)
    exact pow_le_pow_left₀ (sub_nonneg.mpr hlt.le) (by linarith only [bad]) _
  have atcap : 8037909621/1000000000 < FiveRiesz.mixture (1/20) := by norm_num [FiveRiesz.mixture,FiveRiesz.powerKernel]
  have order : FiveRiesz.mixture (1/20)≤FiveRiesz.mixture g := by
    unfold FiveRiesz.mixture; linarith only [mono 10,mono 64]
  exact (not_lt_of_ge hE) (atcap.trans_le (order.trans one))

/-- Choose a genuinely longest chord, with universal comparison to all ten links. -/
theorem longest_chord {X : Config} (hX : onSphereDistinct X)
    (hE : FivePhysical.total FivePhysical.V X ≤ 8037909621/1000000000) :
    ∃ i j : Fin 5, i≠j ∧ SphereFive.dot (point X i) (point X j)< -9/10 ∧
      ∀ k l : Fin 5, k≠l → SphereFive.dot (point X i) (point X j) ≤ SphereFive.dot (point X k) (point X l) := by
  classical
  have cor := correlations_lt hX hE
  have entry (i j : Fin 5) : GeometryLimitClassification.dot (coordinates X i) (coordinates X j)=
      SphereFive.dot (point X i) (point X j) := (dot_eq_sum _ _).symm
  obtain ⟨i,j,ne,hh⟩ := radon_pair (coordinates X) (G:=1/20) (by norm_num)
    (fun i => (entry i i).trans (unit_point hX i))
    (fun i j hn => (entry i j).trans_lt (cor i j hn))
  let S := (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1≠p.2)
  have has : (i,j)∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩
  let f (p : Fin 5 × Fin 5) := SphereFive.dot (point X p.1) (point X p.2)
  obtain ⟨p,hp,H⟩ := Finset.exists_min_image S f ⟨_,has⟩
  refine ⟨p.1,p.2,(Finset.mem_filter.mp hp).2,?_,?_⟩
  · have hmin := H _ has
    rw [entry] at hh
    change _ ≤ SphereFive.dot (point X i) (point X j) at hmin
    linarith only [hh,hmin]
  · intro k l hkl
    exact H (k,l) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hkl⟩)

#print axioms radon_pair
#print axioms correlations_lt
#print axioms longest_chord
end
end FiniteGeometry

