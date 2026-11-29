import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace FivePhase

def rootEquation (q : ℝ) : ℝ :=
  2*(3/2-q)*Real.log (3/2-q)+q*Real.log q

private theorem root_deriv {q : ℝ} (hq : 0<q) (hv : 0<3/2-q) :
    HasDerivAt rootEquation (Real.log q-2*Real.log (3/2-q)-1) q := by
  have hvd := (hasDerivAt_id q).const_sub (3/2:ℝ)
  have h1 := (hvd.mul (hvd.log hv.ne')).const_mul 2
  have h2 := (hasDerivAt_id q).mul (Real.hasDerivAt_log hq.ne')
  unfold rootEquation
  convert h1.add h2 using 1
  · funext z
    dsimp
    ring
  · dsimp
    have hd : (3/2-q)*(-1/(3/2-q)) = -1 := by
      rw [div_eq_mul_inv]
      calc
        _ = -((3/2-q)*(3/2-q)⁻¹) := by ring
        _ = -1 := by rw [mul_inv_cancel₀ hv.ne']
    rw [hd, mul_inv_cancel₀ hq.ne']
    ring

theorem root_strictAnti : StrictAntiOn rootEquation (Set.Ioo 0 (1/2:ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro q hq
    exact (root_deriv hq.1 (by linarith [hq.2])).continuousAt.continuousWithinAt
  · intro q hq
    have hmem := interior_subset hq
    have hq0 := hmem.1
    have hq1 := hmem.2
    rw [(root_deriv hq0 (by linarith)).deriv]
    linarith [Real.log_neg hq0 (by linarith : q<1),
              Real.log_nonneg (by linarith : 1≤3/2-q)]

theorem root_existsUnique :
    ∃! q : ℝ, (0<q ∧ q<1/2) ∧ rootEquation q=0 := by
  have hl : 0 < rootEquation (1/4) := by
    have h2 := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num)
    have h4 : Real.log (1/4:ℝ) = -2*Real.log 2 := by
      rw [show (1/4:ℝ)=((2:ℝ)^2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      push_cast
      ring
    have hv := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<5/4)
    norm_num at hv
    unfold rootEquation
    norm_num only [show (3/2:ℝ)-1/4=5/4 by norm_num]
    linarith
  have hr : rootEquation (1/2)<0 := by
    unfold rootEquation
    rw [show (3/2:ℝ)-1/2=1 by norm_num,Real.log_one]
    linarith [Real.log_neg (by norm_num : (0:ℝ)<1/2) (by norm_num : (1:ℝ)/2<1)]
  have hcont : ContinuousOn rootEquation (Set.Icc (1/4:ℝ) (1/2)) := by
    intro q hq
    exact (root_deriv (by linarith [hq.1]) (by linarith [hq.2])).continuousAt.continuousWithinAt
  obtain ⟨q, hq, he⟩ := intermediate_value_Icc' (show (1/4:ℝ)≤1/2 by norm_num)
      hcont (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hr.le,hl.le⟩)
  have hq0 : 0<q := by linarith [hq.1]
  have hq1 : q<1/2 := lt_of_le_of_ne hq.2 (by intro h; rw [h] at he; linarith)
  refine ⟨q,⟨⟨hq0,hq1⟩,he⟩,?_⟩
  intro x hx
  exact root_strictAnti.injOn hx.1 ⟨hq0,hq1⟩ (hx.2.trans he.symm)

end FivePhase

#print axioms FivePhase.root_existsUnique
