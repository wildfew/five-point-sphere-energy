import FiniteFlatten
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace FiniteAngles
open Real FiveRiesz FiniteTransverse FiniteFlatten
noncomputable section

/-- The projected energy, with the center vertex common to the two shorter gaps. -/
def angular (u t B C : ℝ) : ℝ :=
  mixture (2*u^2-1) + 2*mixture (-u*cos t) + 2*mixture (u*sin (t+B)) +
  2*mixture (u*sin (C-t)) + mixture (-sin B) + mixture (-sin C) + mixture (-cos (B+C))

/-- The loss of the average of the two mixed correlations is absorbed by
the quadratic surplus from their separation. -/
private theorem bent {u m e : ℝ} (hu : 16/1000≤u) (hu' : u≤1/50)
    (hm : 0≤sin m) (hm' : sin m≤21/100) (he : 0≤cos e) :
    2*mixture (u*sin m) ≤ mixture (u*sin (m+e))+mixture (u*sin (m-e)) := by
  let v := u*sin m*cos e
  let d := u*cos m*sin e
  have u0 : 0≤u := by linarith
  have v0 : 0≤v := mul_nonneg (mul_nonneg u0 hm) he
  have x0 := mul_nonneg u0 hm
  have x1 := mul_le_mul hu' hm' hm (by norm_num : (0:ℝ)≤1/50)
  have v1 : v≤u*sin m := by exact mul_le_of_le_one_right x0 (cos_le_one e)
  have v2 : v<1 := by linarith only [x1,v1]
  have x2 : u*sin m≤1/200 := by linarith only [x1]
  have cos2 : 9/10≤cos m^2 := by
    nlinarith only [sin_sq_add_cos_sq m, mul_self_le_mul_self hm hm']
  have cur : 1400≤curvature v := (by norm_num [curvature] : (1400:ℝ)≤curvature 0).trans (curvature_mono v0 v2)
  have sl : FiniteTransverse.slope (u*sin m)≤45 := (slope_mono x2 (by norm_num)).trans (by norm_num [FiniteTransverse.slope])
  have gain : 2*FiniteTransverse.slope (u*sin m)*sin m ≤ curvature v*u*(cos m)^2*(1+cos e) := by
    have large := mul_le_mul (mul_le_mul (mul_le_mul cur hu (by norm_num) ((by norm_num : (0:ℝ)≤1400).trans cur))
      cos2 (by norm_num : (0:ℝ)≤9/10) (mul_nonneg ((by norm_num : (0:ℝ)≤1400).trans cur) u0))
      (show (1:ℝ)≤1+cos e by linarith) (by norm_num) (mul_nonneg (mul_nonneg ((by norm_num : (0:ℝ)≤1400).trans cur) u0) (sq_nonneg _))
    linarith only [large,mul_le_mul sl hm' hm (by norm_num : (0:ℝ)≤45)]
  have plus : v+d=u*sin (m+e) := by dsimp [v,d]; rw [sin_add]; ring
  have minus : v-d=u*sin (m-e) := by dsimp [v,d]; rw [sin_sub]; ring
  have cheap (a : ℝ) : u*sin a<1 := (mul_le_of_le_one_right u0 (sin_le_one a)).trans_lt (by linarith)
  have bound := pair_curvature (show v+d<1 by rw [plus]; exact cheap _) (show v-d<1 by rw [minus]; exact cheap _)
  rw [plus,minus] at bound
  have tang := tangent (s:=v) (show u*sin m<1 by linarith only [x1]) v2
  have loss := mul_le_mul_of_nonneg_right gain (mul_nonneg u0 (sub_nonneg.mpr (cos_le_one e)))
  have corr : (sin e)^2=(1+cos e)*(1-cos e) := by nlinarith only [sin_sq_add_cos_sq e]
  dsimp only [d] at bound
  rw [mul_pow (u*cos m) (sin e), corr] at bound
  dsimp only [v] at tang bound loss
  linarith only [tang, bound, loss]

/-- Center both unequal angles simultaneously. Equality in the core forces the
common vertex to align with the midpoint axis and both gaps to agree. -/
theorem core_angles {u t B C : ℝ} (hu : 16/1000≤u) (hu' : u≤1/50)
    (ht : |t|≤1/200) (hB : 19/100≤B ∧ B≤21/100) (hC : 19/100≤C ∧ C≤21/100) :
    pairs u (sin ((B+C)/2)) ≤ angular u t B C ∧
      (angular u t B C = pairs u (sin ((B+C)/2)) → t=0 ∧ B=C) := by
  let m := (B+C)/2
  let d := (B-C)/2
  let e := t+d
  have u0 : 0<u := by linarith
  have ht' := abs_le.mp ht
  have π3 := Real.pi_gt_three
  have mm : 0<m ∧ m≤21/100 := by dsimp [m]; constructor <;> linarith [hB.1,hB.2,hC.1,hC.2]
  have dd : -(1/100)≤d ∧ d≤1/100 := by dsimp [d]; constructor <;> linarith [hB.1,hB.2,hC.1,hC.2]
  have sm := sin_pos_of_pos_of_lt_pi mm.1 (by linarith only [mm.2,π3])
  have ci := cos_pos_of_mem_Ioo (x:=e) (by dsimp [e]; constructor <;> linarith [dd.1,dd.2,ht'.1,ht'.2])
  have mixed := bent hu hu' sm.le ((sin_le mm.1.le).trans mm.2) ci.le
  rw [show m+e=t+B by dsimp [m,d,e];ring,show m-e=C-t by dsimp [m,d,e];ring] at mixed
  have nonpos {a : ℝ} (ha : 19/100≤a ∧ a≤21/100) : -sin a<1 := by
    have := sin_pos_of_pos_of_lt_pi (show 0<a by linarith [ha.1]) (by linarith [ha.2])
    linarith
  have r0 : -sin m<1 := by linarith only [sm]
  have pole := tangent (r:=-u) (s:=-u*cos t) (by linarith) (by
    nlinarith [neg_one_le_cos t,mul_nonneg u0.le (show 0≤1+cos t by linarith [neg_one_le_cos t])])
  have sumSin : sin B+sin C=2*sin m*cos d := by
    have hb : B=m+d := by dsimp [m,d];ring
    have hc : C=m-d := by dsimp [m,d];ring
    calc
      _ = sin (m+d)+sin (m-d) := by rw [←hb,←hc]
      _ = _ := by rw [sin_add,sin_sub];ring
  have ends : 2*mixture (-sin m)+2*FiniteTransverse.slope (-sin m)*sin m*(1-cos d) ≤ mixture (-sin B)+mixture (-sin C) := by
    have eqn := congrArg (fun x:ℝ => FiniteTransverse.slope (-sin m)*x) sumSin
    dsimp only at eqn
    linarith only [tangent r0 (nonpos hB),tangent r0 (nonpos hC),eqn]
  have baseline : -cos (B+C)=2*(sin m)^2-1 := by
    change -cos (B+C)=2*(sin m)^2-1
    rw [show B+C=2*m by dsimp [m];ring,cos_two_mul]
    nlinarith only [sin_sq_add_cos_sq m]
  have all :
      pairs u (sin m)+2*FiniteTransverse.slope (-u)*u*(1-cos t)+2*FiniteTransverse.slope (-sin m)*sin m*(1-cos d) ≤ angular u t B C := by
    unfold pairs angular
    rw [baseline]
    linarith only [mixed,pole,ends]
  have k₁ : 0<2*FiniteTransverse.slope (-u)*u := by have := slope_pos (show -u<1 by linarith); positivity
  have k₂ : 0<2*FiniteTransverse.slope (-sin m)*sin m := by have := slope_pos r0; positivity
  have n₁ := mul_nonneg k₁.le (sub_nonneg.mpr (cos_le_one t))
  have n₂ := mul_nonneg k₂.le (sub_nonneg.mpr (cos_le_one d))
  constructor
  · change pairs u (sin m) ≤ _
    linarith only [all,n₁,n₂]
  · intro eqn
    change angular u t B C=pairs u (sin m) at eqn
    rw [eqn] at all
    have force {x k : ℝ} (hk : 0<k) (hx : k*(1-cos x)≤0) (lo : -(2*π)<x) (hi : x<2*π) : x=0 := by
      apply (cos_eq_one_iff_of_lt_of_lt lo hi).mp
      have h := nonpos_of_mul_nonpos_right hx hk
      linarith [cos_le_one x]
    have tz := force (x:=t) k₁ (by linarith only [all,n₂]) (by linarith [ht'.1]) (by linarith [ht'.2])
    have dz := force (x:=d) k₂ (by linarith only [all,n₁]) (by linarith [dd.1]) (by linarith [dd.2])
    exact ⟨tz,by dsimp [d] at dz; linarith⟩

theorem depth_window {m : ℝ} (hm : 0.1979297≤m) (hm' : m≤0.2079298) :
    0.1965≤sin m ∧ sin m≤0.2066 := by
  have pi3 := Real.pi_gt_three
  have a := sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(π/2)≤0.1979297) (by linarith) hm
  have b := sin_le_sin_of_le_of_le_pi_div_two (show -(π/2)≤m by linarith) (by linarith) hm'
  have L := neg_le_of_abs_le (sin_bound (x:=0.1979297) (by norm_num))
  have U := le_of_abs_le (sin_bound (x:=0.2079298) (by norm_num))
  norm_num at L U
  exact ⟨by linarith only [a,L],by linarith only [b,U]⟩

#print axioms depth_window
#print axioms core_angles
end
end FiniteAngles
