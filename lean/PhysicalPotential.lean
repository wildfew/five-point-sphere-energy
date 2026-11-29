import CompletelyMonotone
import FiveRiesz
import SphereFive

namespace FivePhysical

open SphereFive
noncomputable section

def V (s : ℝ) : ℝ := (2/s)^10 + (2/s)^64 / 3

def d2 (u v : Vec) : ℝ := (u.x-v.x)^2 + (u.y-v.y)^2 + (u.z-v.z)^2

def distances (c : Config) : List ℝ :=
  [d2 c.a c.b, d2 c.a c.c, d2 c.a c.d, d2 c.a c.e, d2 c.b c.c,
   d2 c.b c.d, d2 c.b c.e, d2 c.c c.d, d2 c.c c.e, d2 c.d c.e]

def total (v : ℝ → ℝ) (c : Config) : ℝ := ((distances c).map v).sum

theorem chord {u v : Vec} (hu : dot u u = 1) (hv : dot v v = 1) :
    d2 u v = 2*(1-dot u v) := by
  unfold dot at *
  unfold d2
  nlinarith only [hu,hv]

theorem signed_derivatives (n : ℕ) (s : ℝ) (hs : 0 < s) :
    0 < (-1:ℝ)^n * iteratedDeriv n V s := by
  have hf : V = FivePointSmoothness.inversePowerPair 10 64 (2^10) (2^64/3) := by
    funext t
    simp only [V, FivePointSmoothness.inversePowerPair, zpow_neg, zpow_natCast,
      div_eq_mul_inv]
    ring
  rw [hf]
  exact FivePointSmoothness.all_orders 10 64 (by decide) (by decide) _ _
    (by norm_num) (by norm_num) n s hs

theorem kernel_identity (t : ℝ) : V (2*(1-t)) = FiveRiesz.mixture t := by
  have h : (2:ℝ)/(2*(1-t)) = 1/(1-t) := by
    by_cases hz : 1-t=0
    · simp [hz]
    · field_simp
  simp only [V, h, FiveRiesz.mixture, FiveRiesz.powerKernel, div_pow, one_pow]

theorem total_agrees {c : Config} (hc : squaredNorms c = [1,1,1,1,1]) :
    total V c = energy FiveRiesz.mixture c := by
  simp [squaredNorms] at hc
  rcases hc with ⟨ha,hb,hc,hd,he⟩
  simp [total,distances,energy,pairProducts,chord,ha,hb,hc,hd,he,kernel_identity]

theorem total_pairs (x y : ℝ) (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) :
    total V (latitudes (-x) (-y)) = FiveRiesz.pairs x y := by
  have hnx : (-x)^2 ≤ 1 := by simpa using hx
  have hny : (-y)^2 ≤ 1 := by simpa using hy
  rw [total_agrees (norms _ _ hnx hny), energy_formula _ _ _ hnx hny]
  simp only [FiveRiesz.pairs, neg_sq, neg_mul_neg]
  ring

/-- A globally strictly completely monotone squared-distance potential and an actual
configuration of five distinct unit vectors which excludes both proposed minimizers. -/
theorem five_point_conjecture_fails :
    (∀ n : ℕ, ∀ s : ℝ, 0 < s → 0 < (-1:ℝ)^n * iteratedDeriv n V s) ∧
    ∃ c : Config, onSphereDistinct c ∧
      total V c < total V (latitudes (-(0:ℝ)) (-(1/2))) ∧
      ∀ r : ℝ, -1 < r → r < 1 → total V c < total V (latitudes (-r) (-r)) := by
  refine ⟨signed_derivatives, latitudes (-(1/50)) (-(1/5)),
    valid _ _ (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [total_pairs _ _ (by norm_num) (by norm_num),
        total_pairs _ _ (by norm_num) (by norm_num)]
    linarith only [FiveRiesz.candidateUpper, FiveRiesz.bipyramidLower]
  · intro r hlo hhi
    have hr : r^2 ≤ 1 := by nlinarith [mul_nonneg (le_of_lt (sub_pos.mpr hhi)) (le_of_lt (sub_pos.mpr hlo))]
    rw [total_pairs _ _ (by norm_num) (by norm_num), total_pairs r r hr hr]
    linarith only [FiveRiesz.candidateUpper, FiveRiesz.squareLower hlo hhi]

#print axioms five_point_conjecture_fails
end
end FivePhysical
