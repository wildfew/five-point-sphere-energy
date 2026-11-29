import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace GeometryLimitClassification
open scoped BigOperators
noncomputable section

abbrev V3 := Fin 3 → ℝ
abbrev Points := Fin 5 → V3
def dot (x y : V3) : ℝ := ∑ k, x k*y k

private def weighted (P : Finset (Fin 5)) (w : Fin 5 → ℝ) (X : Points) : V3 :=
  fun k => ∑ i ∈ P, w i * X i k

private theorem dot_weighted (x : V3) (P : Finset (Fin 5)) (w : Fin 5 → ℝ) (X : Points) :
    dot x (weighted P w X) = ∑ i ∈ P, w i * dot x (X i) := by
  classical
  unfold dot weighted
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  ext i
  apply Finset.sum_congr rfl
  intro k hk
  ring

private theorem dot_symm (u v : V3) : dot u v = dot v u := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i hi
  ring

private theorem dot_self_nonneg (x : V3) : 0 ≤ dot x x := by
  apply Finset.sum_nonneg
  intro i hi
  exact mul_self_nonneg _

private theorem dot_self_zero {x : V3} (hx : dot x x = 0) : ∀ k, x k=0 := by
  intro k
  have hk := Finset.single_le_sum (f := fun j => x j*x j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ k)
  unfold dot at hx
  nlinarith [sq_nonneg (x k)]

private theorem no_one (P : Finset (Fin 5)) (w : Fin 5 → ℝ) (X : Points)
    (hw : ∀ i ∈ P, 0 < w i) (hunit : ∀ i, dot (X i) (X i)=1)
    (hz : ∀ k, weighted P w X k=0) : P.card ≠ 1 := by
  intro hc
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc
  have hk (k : Fin 3) := hz k
  rw [hi] at hk
  simp only [weighted,Finset.sum_singleton] at hk
  have hcoord (k : Fin 3) : X i k = 0 := by
    have h := hk k
    exact (mul_eq_zero.mp h).resolve_left (hw i (hi ▸ Finset.mem_singleton_self i)).ne'
  have hh := hunit i
  simp [dot,hcoord] at hh

private theorem two_support (P : Finset (Fin 5)) (w : Fin 5 → ℝ) (X : Points)
    (hw : ∀ i ∈ P, 0 < w i) (hunit : ∀ i, dot (X i) (X i)=1)
    (hz : ∀ k, weighted P w X k=0) (hc : P.card=2) :
    ∃ i j : Fin 5, i ≠ j ∧ P = {i,j} ∧ ∀ k, X i k = -X j k := by
  classical
  obtain ⟨i,j,hij,hP⟩ := Finset.card_eq_two.mp hc
  have hi : i ∈ P := by rw [hP]; simp
  have hj : j ∈ P := by rw [hP]; simp
  have getZero (k : Fin 3) := hz k
  rw [hP] at getZero
  simp only [weighted,Finset.sum_insert (Finset.notMem_singleton.mpr hij),Finset.sum_singleton] at getZero
  have sw : X i = fun k => -(w j/w i) * X j k := by
    ext k
    have h := getZero k
    have hs : w i ≠ 0 := (hw i hi).ne'
    calc
      X i k = (X i k * w i) / w i := by rw [mul_comm (X i k), mul_div_cancel_left₀ _ hs]
      _ = -(w j * X j k)/w i := by rw [show X i k*w i = -(w j*X j k) by linarith only [h]]
      _ = _ := by ring
  have normD : dot (X i) (X i) = (w j/w i)^2 * dot (X j) (X j) := by
    rw [sw]
    unfold dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hunitI := hunit i
  have hunitJ := hunit j
  have hpos := div_pos (hw j hj) (hw i hi)
  have heq : w j/w i=1 := by
    rw [hunitI,hunitJ,mul_one] at normD
    nlinarith only [normD,hpos,sq_nonneg (w j/w i-1),mul_pos hpos (show 0<w j/w i+1 by linarith)]
  refine ⟨i,j,hij,hP,?_⟩
  intro k
  rw [congrFun sw k, heq]
  ring

private def augmented (X : Points) (i : Fin 5) : Fin 4 → ℝ := Fin.cons 1 (X i)

private theorem supports (X : Points)
    (hunit : ∀ i, dot (X i) (X i)=1)
    (hgram : ∀ i j, i ≠ j → dot (X i) (X j) ≤ 0) :
    ∃ (P N : Finset (Fin 5)) (v w : Fin 5 → ℝ), Disjoint P N ∧ P.card=2 ∧
      2≤N.card ∧ N.card≤3 ∧ (∀ i∈P, (0:ℝ) < v i) ∧ (∀ i∈N, (0:ℝ) < w i) ∧
      (∀ k, weighted P v X k=0) ∧ (∀ k, weighted N w X k=0) := by
  classical
  have hnot : ¬ LinearIndependent ℝ (augmented X) := by
    intro hind
    have hcard := LinearIndependent.fintype_card_le_finrank hind
    have hdim : Module.finrank ℝ (Fin 4 → ℝ) =4 := by simp
    rw [hdim] at hcard
    norm_num at hcard
  obtain ⟨f,hf,i₀,hi₀⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have htot := congrFun hf 0
  have hcoord (k : Fin 3) := congrFun hf (Fin.succ k)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_zero,Fin.cons_succ,augmented,Pi.zero_apply,mul_one] at htot hcoord
  let P := Finset.univ.filter fun i => 0 < f i
  let N := Finset.univ.filter fun i => f i < 0
  have hsep : Disjoint P N := Finset.disjoint_filter.mpr fun i _ h₁ h₂ => (not_lt_of_gt h₁) h₂
  have hcard : P.card+N.card≤5 := by
    rw [← Finset.card_union_of_disjoint hsep]
    exact (Finset.card_le_card (Finset.union_subset (Finset.subset_univ _) (Finset.subset_univ _))).trans (by decide)
  have eqcoeff (i : Fin 5) :
      (if 0<f i then f i else 0) - (if f i<0 then -f i else 0)=f i := by
    by_cases hp : 0<f i <;> by_cases hn : f i<0 <;> simp [hp,hn] <;> linarith
  have hsum (k : Fin 3) : weighted P f X k - weighted N (fun i => -f i) X k=0 := by
    unfold weighted
    simp only [P,N,Finset.sum_filter]
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ i : Fin 5, f i * X i k := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hpos : 0<f i
        · simp [hpos, not_lt_of_gt hpos]
        · by_cases hneg : f i<0
          · simp [hpos,hneg]
          · have hz : f i=0 := by linarith
            simp [hz]
      _ = 0 := hcoord k
  have signed_zero (i : Fin 5 → ℝ) (P' N' : Finset (Fin 5))
      (hp : ∀ j : Fin 5, j ∈ P' → (0:ℝ) < i j) (hn : ∀ j : Fin 5, j ∈ N' → i j < (0:ℝ)) (hdis : Disjoint P' N')
      (hweighted : ∀ k, weighted P' i X k - weighted N' (fun j => -i j) X k=0) :
      ∀ k, weighted P' i X k=0 := by
    let W := weighted P' i X
    have heq : weighted N' (fun j => -i j) X = W := by
      ext k; symm; exact sub_eq_zero.mp (hweighted k)
    have hd : dot W W ≤ 0 := by
      have hdot := dot_weighted W N' (fun j => -i j) X
      rw [heq] at hdot
      rw [hdot]
      apply Finset.sum_nonpos
      intro j hj
      apply mul_nonpos_of_nonneg_of_nonpos (by linarith only [hn j hj])
      rw [dot_symm W (X j)]
      change dot (X j) (weighted P' i X) ≤ 0
      rw [dot_weighted]
      apply Finset.sum_nonpos
      intro l hl
      have hne : j ≠ l := fun h => Finset.disjoint_left.mp hdis hl (h ▸ hj)
      exact mul_nonpos_of_nonneg_of_nonpos (hp l hl).le (hgram j l hne)
    exact dot_self_zero (le_antisymm hd (dot_self_nonneg _))
  have hPsign (i) (hi : i∈P) : 0<f i := (Finset.mem_filter.mp hi).2
  have hNsign (i) (hi : i∈N) : f i<0 := (Finset.mem_filter.mp hi).2
  have hzeros := signed_zero f P N hPsign hNsign hsep hsum
  have hnzeros (k : Fin 3) : weighted N (fun j => -f j) X k=0 := by
    linarith only [hsum k,hzeros k]
  have has_pos (g : Fin 5 → ℝ) (ht : (∑ i,g i)=0) (hk : g i₀≠0) : ∃ j, 0<g j := by
    by_contra! h
    have hneg := Finset.single_le_sum (f := fun j => -g j)
      (fun j _ => neg_nonneg.mpr (h j)) (Finset.mem_univ i₀)
    rw [Finset.sum_neg_distrib,ht,neg_zero] at hneg
    have hzero : g i₀=0 := by linarith only [hneg,h i₀]
    exact hk hzero
  obtain ⟨ip,hip⟩ := has_pos f htot hi₀
  obtain ⟨ineg,hineg⟩ := has_pos (fun j => -f j) (by rw [Finset.sum_neg_distrib,htot,neg_zero]) (neg_ne_zero.mpr hi₀)
  have hPcard := Finset.card_pos.mpr (show P.Nonempty from ⟨ip,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hip⟩⟩)
  have hNcard := Finset.card_pos.mpr (show N.Nonempty from ⟨ineg,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith only [hineg]⟩⟩)
  have hnone := no_one P f X hPsign hunit hzeros
  have hntwo := no_one N (fun i => -f i) X (fun i hi => neg_pos.mpr (hNsign i hi)) hunit hnzeros
  rcases (show P.card=2 ∨ N.card=2 by omega) with h|h
  · exact ⟨P,N,f,(fun i => -f i),hsep,h,by omega,by omega,hPsign,
      (fun i hi => neg_pos.mpr (hNsign i hi)),hzeros,hnzeros⟩
  · exact ⟨N,P,(fun i => -f i),f,hsep.symm,h,by omega,by omega,
      (fun i hi => neg_pos.mpr (hNsign i hi)),hPsign,hnzeros,hzeros⟩

/-- Any five unit vectors in three-space with off-diagonal products at most zero
contain an antipodal pair. -/
theorem antipodal_pair (X : Points) (hunit : ∀ i, dot (X i) (X i)=1)
    (hgram : ∀ i j, i ≠ j → dot (X i) (X j) ≤ 0) :
    ∃ i j : Fin 5, i ≠ j ∧ ∀ k, X i k = -X j k := by
  obtain ⟨P,N,v,w,_,hP,_,_,hv,_,hz,_⟩ := supports X hunit hgram
  obtain ⟨i,j,hh,_,ha⟩ := two_support P v X hv hunit hz hP
  exact ⟨i,j,hh,ha⟩

theorem orthogonal_of_antipodal (X : Points)
    (hgram : ∀ i j, i ≠ j → dot (X i) (X j) ≤ 0)
    {a b c : Fin 5} (hac : a≠c) (hbc : b≠c) (hanti : ∀ k,X a k = -X b k) :
    dot (X a) (X c)=0 := by
  have hneg : dot (X a) (X c) = -dot (X b) (X c) := by
    unfold dot
    simp only [hanti, neg_mul,Finset.sum_neg_distrib]
  linarith only [hneg,hgram a c hac,hgram b c hbc]

/-- A strictly positively weighted third vertex rules out diameter degeneration of
the other two in a nonpositive Gram triple. -/
theorem balanced_pair_gt_neg_one {u v z : V3} {α β γ : ℝ}
    (hu : dot u u=1) (hv : dot v v=1) (hz : dot z z=1)
    (huz : dot u z≤0) (hvz : dot v z≤0) (hγ : 0<γ)
    (hbal : ∀ k, α*u k+β*v k+γ*z k=0) : -1<dot u v := by
  by_contra! hh
  let t : V3 := fun k => u k+v k
  have ht : dot t t = dot u u + 2*dot u v + dot v v := by
    simp only [t,dot,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have ht0 : dot t t = 0 := by linarith only [ht,hu,hv,hh,dot_self_nonneg t]
  have hanti (k : Fin 3) : u k = -v k := by
    have hk := dot_self_zero ht0 k
    change u k+v k=0 at hk
    linarith only [hk]
  have hpair : dot u z = - dot v z := by
    simp only [dot,hanti,neg_mul,Finset.sum_neg_distrib]
  have hu0 : dot u z=0 := by linarith only [hpair,huz,hvz]
  have hv0 : dot v z=0 := by linarith only [hpair,hu0]
  have hs : α*dot u z + β*dot v z + γ*dot z z = 0 := by
    simp only [dot,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro k _
    calc
      _ = (α*u k+β*v k+γ*z k)*z k := by ring
      _ = 0 := by rw [hbal,zero_mul]
  rw [hu0,hv0,hz] at hs
  linarith only [hs,hγ]

private theorem label_permutation (a b c d e : Fin 5)
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hae : a≠e)
    (hbc : b≠c) (hbd : b≠d) (hbe : b≠e) (hcd : c≠d) (hce : c≠e) (hde : d≠e) :
    ∃ σ : Equiv.Perm (Fin 5), σ 0=a ∧ σ 1=b ∧ σ 2=c ∧ σ 3=d ∧ σ 4=e := by
  let f : Fin 5 → Fin 5 := ![a,b,c,d,e]
  have hi : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f,Ne.symm]
  exact ⟨Equiv.ofBijective f hi.bijective_of_finite,rfl,rfl,rfl,rfl,rfl⟩

/-- Classification with the relabeling, all three equatorial incidences and the
positive normalized barycentric weights exposed for geometric limit arguments. -/
theorem classify (X : Points) (hunit : ∀ i, dot (X i) (X i)=1)
    (hgram : ∀ i j, i ≠ j → dot (X i) (X j) ≤ 0) :
    ∃ σ : Equiv.Perm (Fin 5),
      (∀ k, X (σ 0) k = -X (σ 1) k) ∧
      (∀ j : Fin 5, 2≤j.val → dot (X (σ 0)) (X (σ j))=0) ∧
      ((∀ k, X (σ 2) k = -X (σ 3) k) ∨
        ∃ α β γ : ℝ, 0<α ∧ 0<β ∧ 0<γ ∧ α+β+γ=1 ∧
          ∀ k, α*X (σ 2) k+β*X (σ 3) k+γ*X (σ 4) k=0) := by
  classical
  obtain ⟨P,N,v,w,hd,hP,hlo,hhi,hv,hw,hzP,hzN⟩ := supports X hunit hgram
  obtain ⟨a,b,hab,hpair,hanti⟩ := two_support P v X hv hunit hzP hP
  have hsepa {i} (hi : i∈N) : a≠i ∧ b≠i := by
    have hdisj := Finset.disjoint_left.mp hd
    constructor
    · rintro rfl
      exact hdisj (by simp [hpair]) hi
    · rintro rfl
      exact hdisj (by simp [hpair]) hi
  have hortho (σ : Equiv.Perm (Fin 5)) (ha : σ 0=a) (hb : σ 1=b) (j : Fin 5) (hj : 2≤j.val) :
      dot (X (σ 0)) (X (σ j))=0 := by
    apply orthogonal_of_antipodal X hgram (b:=σ 1)
    · exact fun hh => (show (0:Fin 5)≠j by omega) (σ.injective hh)
    · exact fun hh => (show (1:Fin 5)≠j by omega) (σ.injective hh)
    · simpa [ha,hb] using hanti
  rcases (show N.card=2 ∨ N.card=3 by omega) with htwo|hthree
  · obtain ⟨c,d,hcd,hn,ha₂⟩ := two_support N w X hw hunit hzN htwo
    obtain ⟨hac,hbc⟩ := hsepa (i:=c) (by simp [hn])
    obtain ⟨had,hbd⟩ := hsepa (i:=d) (by simp [hn])
    have hcard : (P ∪ N).card < (Finset.univ : Finset (Fin 5)).card := by
      rw [Finset.card_union_of_disjoint hd,hP,htwo]; decide
    obtain ⟨e,_,he⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have he4 : a≠e ∧ b≠e ∧ c≠e ∧ d≠e := by
      simp [hpair,hn,eq_comm] at he
      exact ⟨he.2.2.1,he.2.2.2,he.1,he.2.1⟩
    obtain ⟨σ,sa,sb,sc,sd,se⟩ := label_permutation a b c d e hab hac had he4.1 hbc hbd
      he4.2.1 hcd he4.2.2.1 he4.2.2.2
    exact ⟨σ,by simpa [sa,sb] using hanti,hortho σ sa sb,Or.inl (by simpa [sc,sd] using ha₂)⟩
  · obtain ⟨c,d,e,hcd,hce,hde,hn⟩ := Finset.card_eq_three.mp hthree
    have hcm : c∈N := by simp [hn]
    have hdm : d∈N := by simp [hn]
    have hem : e∈N := by simp [hn]
    obtain ⟨hac,hbc⟩ := hsepa hcm
    obtain ⟨had,hbd⟩ := hsepa hdm
    obtain ⟨hae,hbe⟩ := hsepa hem
    obtain ⟨σ,sa,sb,sc,sd,se⟩ := label_permutation a b c d e hab hac had hae hbc hbd hbe hcd hce hde
    let T := w c+w d+w e
    have hT : 0<T := by dsimp only [T]; linarith only [hw c hcm,hw d hdm,hw e hem]
    have hsum (k : Fin 3) : w c*X c k+w d*X d k+w e*X e k=0 := by
      have hh := hzN k
      simp only [weighted,hn,Finset.sum_insert (show c∉({d,e}:Finset _) by simp [hcd,hce]),
        Finset.sum_insert (Finset.notMem_singleton.mpr hde),Finset.sum_singleton] at hh
      linarith only [hh]
    refine ⟨σ,by simpa [sa,sb] using hanti,hortho σ sa sb,Or.inr ⟨w c/T,w d/T,w e/T,
      div_pos (hw c hcm) hT,div_pos (hw d hdm) hT,div_pos (hw e hem) hT,?_,?_⟩⟩
    · rw [←add_div,←add_div]; exact div_self hT.ne'
    · intro k
      rw [sc,sd,se,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,←add_div,hsum,zero_div]

#print axioms balanced_pair_gt_neg_one
#print axioms classify

#print axioms antipodal_pair
end
end GeometryLimitClassification
