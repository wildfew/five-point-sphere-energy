import PhaseCore
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

noncomputable section

namespace FivePhase

def values (c : ℝ) : Set ℝ := {t | ∃ a ≥ 0, ∃ b ≥ 0, t = energy c a b}
def squares (c : ℝ) : Set ℝ := {t | ∃ s ≥ 0, t = energy c s s}
def ground (c : ℝ) : ℝ := sInf (values c)
def squareGround (c : ℝ) : ℝ := sInf (squares c)

private theorem values_bdd (c : ℝ) : BddBelow (values c) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨a, _, b, _, rfl⟩
  unfold energy
  linarith only [Real.exp_pos (-a), Real.exp_pos (-b), Real.exp_pos (c*a*b)]

private theorem square_subset (c : ℝ) : squares c ⊆ values c := by
  rintro t ⟨a, ha, rfl⟩
  exact ⟨a,ha,a,ha,rfl⟩

theorem ground_le_square (c : ℝ) : ground c ≤ squareGround c :=
  csInf_le_csInf (values_bdd c) ⟨_,0,le_rfl,rfl⟩ (square_subset c)

theorem squareGround_le (c : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    squareGround c ≤ energy c s s :=
  csInf_le ((values_bdd c).mono (square_subset c)) ⟨s,hs,rfl⟩

theorem ground_le_ten (c : ℝ) : ground c ≤ 10 := by
  by_contra! h
  let d := ground c-10
  have hd : 0 < d := sub_pos.mpr h
  let a := 4/d
  have ha : 0 < a := div_pos (by norm_num) hd
  have hbound : ground c ≤ energy c a 0 :=
    csInf_le (values_bdd c) ⟨a,ha.le,0,le_rfl,rfl⟩
  have hcancel : Real.exp a * Real.exp (-a) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsmall : a*Real.exp (-a) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp a) (Real.exp_pos (-a)).le
    nlinarith only [hmul,hcancel,Real.exp_pos (-a)]
  have hprod : a*d = 4 := by dsimp [a]; field_simp
  simp [energy] at hbound
  have hgap : d ≤ 2*Real.exp (-a) := by dsimp [d]; linarith
  nlinarith only [hprod,hsmall,mul_le_mul_of_nonneg_left hgap ha.le]

private theorem sublevel_bounds {c a b t : ℝ} (hc : 0<c) (ha : 0≤a) (hb : 0≤b)
    (ht : t<10) (h : energy c a b ≤ t) :
    (10-t)/2 ≤ a ∧ a ≤ 1/(c*((10-t)/2)) := by
  have harg := mul_nonneg (mul_nonneg hc.le ha) hb
  have hE := Real.one_le_exp_iff.mpr harg
  unfold energy at h
  have hla : (10-t)/2 ≤ a := by
    linarith only [h,hE,Real.add_one_le_exp (-a),Real.exp_pos (-b)]
  have hlb : (10-t)/2 ≤ b := by
    linarith only [h,hE,Real.add_one_le_exp (-b),Real.exp_pos (-a)]
  have hup : c*a*b ≤ 1 := by
    linarith only [h,ht,Real.add_one_le_exp (c*a*b),Real.exp_pos (-a),Real.exp_pos (-b)]
  refine ⟨hla, (le_div_iff₀ (mul_pos hc (by linarith))).mpr ?_⟩
  nlinarith only [hup,mul_le_mul_of_nonneg_left hlb (mul_nonneg hc.le ha)]

private theorem partialA (c a b : ℝ) :
    HasDerivAt (fun t => energy c t b)
      (-2*Real.exp (-a)+4*(c*b)*Real.exp (c*a*b)) a := by
  unfold energy
  have h1 := (((hasDerivAt_id a).neg.exp.const_mul 2).const_add 4).add_const (2*Real.exp (-b))
  have h2 := ((((hasDerivAt_id a).const_mul c).mul_const b).exp).const_mul 4
  convert h1.add h2 using 1
  dsimp
  ring

theorem diagonal_of_low_minimum {c a b : ℝ} (hc : 0<c) (ha : 0<a)
    (hb : 0<b) (ht : energy c a b ≤ 10)
    (hm : ∀ x ≥ 0, ∀ y ≥ 0, energy c a b ≤ energy c x y) : a = b := by
  have derivZero (x y : ℝ) (hx : 0<x) (hmin : ∀ t ≥ 0, energy c x y ≤ energy c t y) :
      -2*Real.exp (-x)+4*(c*y)*Real.exp (c*x*y) = 0 := by
    have hM : IsMinOn (fun z => energy c z y) (Set.Ioi 0) x :=
      isMinOn_iff.mpr fun t ht => hmin t (le_of_lt ht)
    exact (hM.isLocalMin (isOpen_Ioi.mem_nhds hx)).hasDerivAt_eq_zero (partialA c x y)
  have hA := derivZero a b ha fun t ht => hm t ht b hb.le
  have hB := derivZero b a hb fun t ht => by
    rw [energy_comm c b a,energy_comm c t a]
    exact hm a ha.le t ht
  rw [show c*b*a=c*a*b by ring] at hB
  have hba : a*Real.exp (-a) = b*Real.exp (-b) := by
    nlinarith only [congrArg (fun t:ℝ => a*t) hA,congrArg (fun t:ℝ => b*t) hB]
  have hratio : 2*(c*a*b)*Real.exp (c*a*b) = a*Real.exp (-a) := by
    nlinarith only [congrArg (fun t:ℝ => a*t) hA]
  rcases lt_trichotomy a b with hab | hab | hab
  · exact False.elim ((not_lt_of_ge ht) (unequal_stationary_strict hc ha hab hba hratio))
  · exact hab
  · have hr : 2*(c*b*a)*Real.exp (c*b*a) = b*Real.exp (-b) := by
      rw [show c*b*a=c*a*b by ring, hratio, hba]
    have hbound := unequal_stationary_strict hc hb hab hba.symm hr
    rw [energy_comm c b a] at hbound
    linarith

/-- Full minimization identity for equal weights at every positive critical
scale. No auxiliary stationarity or attainment hypothesis is required. -/
theorem ground_eq_min_square_ten {c : ℝ} (hc : 0<c) :
    ground c = min (squareGround c) 10 := by
  refine le_antisymm (le_min (ground_le_square c) (ground_le_ten c)) ?_
  apply le_csInf (show (values c).Nonempty from ⟨_,0,le_rfl,0,le_rfl,rfl⟩)
  rintro t ⟨a,ha,b,hb,rfl⟩
  by_cases hhigh : 10 ≤ energy c a b
  · exact (min_le_right _ _).trans hhigh
  have ht := lt_of_not_ge hhigh
  let t := energy c a b
  let M := 1/(c*((10-t)/2))
  let I := Set.Icc (0:ℝ) M
  have box (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (hxy : energy c x y ≤ t) :
      (x,y) ∈ I ×ˢ I := by
    have h1 := sublevel_bounds hc hx hy ht hxy
    have h2 := sublevel_bounds hc hy hx ht (by rwa [energy_comm c y x])
    exact ⟨⟨hx,h1.2⟩,⟨hy,h2.2⟩⟩
  have hin := box a b ha hb le_rfl
  let f := fun z : ℝ × ℝ => energy c z.1 z.2
  have hcont : Continuous f := by unfold f energy; fun_prop
  have hcompact : IsCompact (I ×ˢ I) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨i,j⟩,hp,hmin⟩ := hcompact.exists_isMinOn ⟨_,hin⟩ hcont.continuousOn
  have hij : energy c i j ≤ t := (isMinOn_iff.mp hmin) (a,b) hin
  have hi : 0 ≤ i := hp.1.1
  have hj : 0 ≤ j := hp.2.1
  have li := (sublevel_bounds hc hi hj ht hij).1
  have lj := (sublevel_bounds hc hj hi ht (by rwa [energy_comm c j i])).1
  have ht' : t < 10 := ht
  have hij' : i=j := diagonal_of_low_minimum hc (by linarith) (by linarith) (hij.trans ht.le) (by
    intro x hx y hy
    by_cases hxy : energy c x y ≤ t
    · exact (isMinOn_iff.mp hmin) (x,y) (box x y hx hy hxy)
    · exact hij.trans (le_of_not_ge hxy))
  rw [← hij'] at hij
  exact (min_le_left _ _).trans ((squareGround_le c hi).trans hij)

end FivePhase

#print axioms FivePhase.ground_eq_min_square_ten
