import KernelLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real
namespace FiveScale

theorem gaussian_normalization (t g : ℝ) :
    Kernel.gaussian.cost t g = exp t * exp (-(t/2) * (2*(1-g))) := by
  rw [← Real.exp_add]
  unfold Kernel.cost Kernel.logProfile
  congr 1
  ring

theorem riesz_normalization (t g : ℝ) (hg : g<1) :
    Kernel.riesz.cost t g = (1-g)^(-t) := by
  rw [Real.rpow_def_of_pos (by linarith : 0<1-g)]
  unfold Kernel.cost Kernel.logProfile
  congr 1
  ring

#print axioms gaussian_normalization
#print axioms riesz_normalization
end FiveScale

