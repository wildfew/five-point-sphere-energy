import FiniteLocalModel
import Mathlib.Topology.Order.Compact

open Set
namespace FiveFiniteLocal

theorem min_coordinate_zero {F : ℝ → ℝ} {a b t d : ℝ}
    (ht : t∈Icc a b) (hf : HasDerivAt F d t) (hm : IsMinOn F (Icc a b) t)
    (hl : t=a → d<0) (hr : t=b → 0<d) : d=0 := by
  have dir (z : ℝ) (hz : z∈Icc a b) : 0≤(z-t)*d := by
    have hcone := sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc a b).segment_subset ht hz)
    simpa only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,smul_eq_mul]
      using hm.localize.hasFDerivWithinAt_nonneg hf.hasDerivWithinAt hcone
  rcases lt_trichotomy d 0 with h|h|h
  · have ht' : t<b := lt_of_le_of_ne ht.2 (fun hh => (lt_asymm h (hr hh)))
    exact False.elim ((not_lt_of_ge (dir b ⟨ht.1.trans ht.2,le_rfl⟩))
      (mul_neg_of_pos_of_neg (sub_pos.mpr ht') h))
  · exact h
  · have ht' : a<t := lt_of_le_of_ne ht.1 (fun hh => lt_asymm h (hl hh.symm))
    exact False.elim ((not_lt_of_ge (dir a ⟨le_rfl,ht.1.trans ht.2⟩))
      (mul_neg_of_neg_of_pos (sub_neg.mpr ht') h))

theorem secant_eq {F D : ℝ → ℝ} {a b s t : ℝ} (hs : s∈Icc a b) (ht : t∈Icc a b)
    (hd : ∀ x∈Icc a b, HasDerivAt F (D x) x) :
    ∃ z∈Icc a b, F t-F s=D z*(t-s) := by
  have ordered {u v : ℝ} (hu : u∈Icc a b) (hv : v∈Icc a b) (h : u<v) :
      ∃ z∈Icc a b, F v-F u=D z*(v-u) := by
    have hi : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope F D h
      (fun k hk => (hd k (hi hk)).continuousAt.continuousWithinAt)
      (fun k hk => hd k (hi (Ioo_subset_Icc_self hk)))
    exact ⟨z,hi (Ioo_subset_Icc_self hz),((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩
  rcases lt_trichotomy s t with h|rfl|h
  · exact ordered hs ht h
  · exact ⟨s,hs,by simp⟩
  · obtain ⟨z,hz,he⟩ := ordered ht hs h
    exact ⟨z,hz,by linarith only [he]⟩

theorem secant_nonsingular {A B C D x y : ℝ}
    (hA : 1280≤A) (hD : 26≤D) (hB : 0≤B ∧ B≤177) (hC : 0≤C ∧ C≤177)
    (h1 : A*x+B*y=0) (h2 : C*x+D*y=0) : x=0 ∧ y=0 := by
  have ha : 0≤A := by linarith
  have low := mul_le_mul hA hD (by norm_num : (0:ℝ)≤26) ha
  have high := mul_le_mul hB.2 hC.2 hC.1 (by norm_num : (0:ℝ)≤177)
  have det : 0<A*D-B*C := by linarith only [low,high]
  have hx : (A*D-B*C)*x=0 := by linear_combination D*h1-B*h2
  have hy : (A*D-B*C)*y=0 := by linear_combination A*h2-C*h1
  exact ⟨(mul_eq_zero.mp hx).resolve_left det.ne',(mul_eq_zero.mp hy).resolve_left det.ne'⟩

end FiveFiniteLocal
