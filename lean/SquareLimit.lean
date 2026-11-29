import GroundUpper

open Filter Topology Real SphereFive
namespace FiveSquare
noncomputable section

/-- Four cross edges between the pairs (a,b) and (c,d). -/
def crossMean (X : Config) : ℝ :=
  (dot X.a X.c + dot X.a X.d + dot X.b X.c + dot X.b X.d) / 4

def poleA (X : Config) : ℝ := (dot X.a X.e + dot X.b X.e) / 2
def poleB (X : Config) : ℝ := (dot X.c X.e + dot X.d X.e) / 2

private theorem tangent (x m : ℝ) : exp m * (1 + (x-m)) ≤ exp x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-m)) (exp_pos m).le
  rw [← exp_add] at h
  convert h using 1 <;> congr 1 <;> ring

private theorem jensen2 (x y m : ℝ) (hm : x+y=2*m) :
    2*exp m ≤ exp x+exp y := by
  nlinarith only [tangent x m, tangent y m, congrArg (fun t : ℝ => exp m*t) hm]

private theorem jensen4 (x y z t m : ℝ) (hm : x+y+z+t=4*m) :
    4*exp m ≤ exp x+exp y+exp z+exp t := by
  nlinarith only [tangent x m, tangent y m, tangent z m, tangent t m,
    congrArg (fun s : ℝ => exp m*s) hm]

def support (p K w : ℝ) (X : Config) : ℝ :=
  4*exp (p*crossMean X) + 2*exp (p*poleA X) +
  2*exp (p*poleB X) + 4*w*exp (K*crossMean X)

private theorem crossJensen (t : ℝ) (X : Config) : 4*exp (t*crossMean X) ≤
    exp (t*dot X.a X.c) + exp (t*dot X.a X.d) +
    exp (t*dot X.b X.c) + exp (t*dot X.b X.d) := by
  apply jensen4
  unfold crossMean
  ring

/-- The support comes directly from all ten Gaussian pair terms. -/
theorem gaussian_support (p K : ℝ) {w : ℝ} (hw : 0 ≤ w) (X : Config) :
    support p K w X ≤ FiveScale.total .gaussian .gaussian p K w X := by
  have hA := jensen2 (p*dot X.a X.e) (p*dot X.b X.e) (p*poleA X) (by unfold poleA; ring)
  have hB := jensen2 (p*dot X.c X.e) (p*dot X.d X.e) (p*poleB X) (by unfold poleB; ring)
  have hS : 4*exp (p*crossMean X)+2*exp (p*poleA X)+2*exp (p*poleB X) ≤
      energy ((FiveScale.Kernel.gaussian).cost p) X := by
    simp [energy, pairProducts, FiveScale.Kernel.cost, FiveScale.Kernel.logProfile]
    linarith only [hA,hB,crossJensen p X,exp_pos (p*dot X.a X.b),exp_pos (p*dot X.c X.d)]
  have hH : 4*exp (K*crossMean X) ≤ energy ((FiveScale.Kernel.gaussian).cost K) X := by
    simp [energy, pairProducts, FiveScale.Kernel.cost, FiveScale.Kernel.logProfile]
    linarith only [crossJensen K X,exp_pos (K*dot X.a X.b),exp_pos (K*dot X.c X.d),
      exp_pos (K*dot X.a X.e),exp_pos (K*dot X.b X.e),
      exp_pos (K*dot X.c X.e),exp_pos (K*dot X.d X.e)]
  unfold support FiveScale.total
  linarith only [add_le_add hS (mul_le_mul_of_nonneg_left hH hw)]

theorem critical_le {c w a b : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    FiveScale.criticalValue c w ≤ FiveScale.profile c w a b := by
  apply csInf_le _ (show FiveScale.profile c w a b ∈
    {v | ∃ a ≥ (0:ℝ), ∃ b ≥ (0:ℝ), v = FiveScale.profile c w a b} from ⟨a,ha,b,hb,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨x,_,y,_,rfl⟩
  unfold FiveScale.profile
  positivity

/-- Simultaneously bounds four multiplicative errors on the retained edges. -/
private def factor (u v z t : ℝ) := max (max (exp u) (exp v)) (max (exp z) (exp t))

private theorem factor_to_one {u v z t : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => factor (u n) (v n) (z n) (t n)) atTop (𝓝 1) := by
  simpa [factor] using ((Real.continuous_exp.continuousAt.tendsto.comp hu).max
    (Real.continuous_exp.continuousAt.tendsto.comp hv)).max
    ((Real.continuous_exp.continuousAt.tendsto.comp hz).max
    (Real.continuous_exp.continuousAt.tendsto.comp ht))

private theorem exponential_bound {u x y M : ℝ} (hu : x ≤ u+y) (hm : exp u ≤ M) :
    exp x ≤ M*exp y := by
  calc
    _ ≤ exp (u+y) := exp_le_exp.mpr hu
    _ = exp u * exp y := exp_add _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (exp_pos _).le

/-- A varying nonnegative test depth can escape to infinity in this comparison. -/
theorem critical_comparison {c w p K A B u v z t : ℝ} {X : Config}
    (hw : 0 ≤ w) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : 0 ≤ u+p*crossMean X) (hv : -A ≤ v+p*poleA X)
    (hz : -B ≤ z+p*poleB X) (ht : c*A*B ≤ t+K*crossMean X) :
    FiveScale.criticalValue c w ≤ factor u v z t * FiveScale.total .gaussian .gaussian p K w X := by
  let M := factor u v z t
  have h₁ : exp u ≤ M := (le_max_left ..).trans (le_max_left ..)
  have h₂ : exp v ≤ M := (le_max_right ..).trans (le_max_left ..)
  have h₃ : exp z ≤ M := (le_max_left ..).trans (le_max_right ..)
  have h₄ : exp t ≤ M := (le_max_right ..).trans (le_max_right ..)
  have hM : 0 ≤ M := (exp_pos _).le.trans h₁
  apply (critical_le hw hA hB).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (gaussian_support p K hw X) hM)
  have he₁ := exponential_bound hu h₁
  have he₂ := exponential_bound hv h₂
  have he₃ := exponential_bound hz h₃
  have he₄ := mul_le_mul_of_nonneg_left (exponential_bound ht h₄) hw
  rw [exp_zero] at he₁
  unfold FiveScale.profile support
  change _ ≤ M*_
  linarith only [he₁,he₂,he₃,he₄]

private theorem zero_times_bounded {u v : ℕ → ℝ} {B : ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hv : ∀ᶠ n in atTop, |v n| ≤ B) :
    Tendsto (fun n => u n*v n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n => |u n| * B) atTop (𝓝 0) by simpa using hu.abs.mul_const B)
    (Eventually.of_forall (fun _ => abs_nonneg _))
  filter_upwards [hv] with n hn
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)

private theorem clip_error (a b : ℝ) :
    |max a 0 * max b 0 - a*b| ≤ max (-a) 0 * max (-b) 0 + max (-(a*b)) 0 := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · simp [max_eq_left ha,max_eq_left hb,max_eq_right (neg_nonpos.mpr ha),
      max_eq_right (neg_nonpos.mpr hb)]
  · have h := mul_nonpos_of_nonneg_of_nonpos ha hb
    simp [max_eq_left ha,max_eq_right hb,max_eq_right (neg_nonpos.mpr ha),
      max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h]
  · have h := mul_nonpos_of_nonpos_of_nonneg ha hb
    simp [max_eq_right ha,max_eq_left hb,max_eq_right (neg_nonpos.mpr hb),
      max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h]
  · have h := mul_nonneg_of_nonpos_of_nonpos ha hb
    simp [max_eq_right ha,max_eq_right hb,max_eq_left (neg_nonneg.mpr ha),
      max_eq_left (neg_nonneg.mpr hb),max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h]

private theorem clipped_product {a b : ℕ → ℝ}
    (ha : Tendsto (fun n => max (-a n) 0) atTop (𝓝 0))
    (hb : Tendsto (fun n => max (-b n) 0) atTop (𝓝 0))
    (hab : Tendsto (fun n => max (-(a n*b n)) 0) atTop (𝓝 0)) :
    Tendsto (fun n => max (a n) 0 * max (b n) 0 - a n*b n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto _ atTop (𝓝 (0:ℝ)) by simpa using (ha.mul hb).add hab)
    (Eventually.of_forall (fun _ => abs_nonneg _))
  exact Eventually.of_forall (fun n => clip_error _ _)

/-- Data at the square limit, phrased in scaled signed depths. The hypotheses concern
edge means and depths only; the depths themselves need not converge or be bounded. -/
structure CriticalData (X : ℕ → Config) (p K a b s : ℕ → ℝ) (c : ℝ) : Prop where
  scale : Tendsto s atTop (𝓝 1)
  ratio : Tendsto (fun n => K n / p n^2) atTop (𝓝 c)
  bound : ∃ C : ℝ, ∀ᶠ n in atTop, |a n*b n| ≤ C
  negA : Tendsto (fun n => max (-a n) 0) atTop (𝓝 0)
  negB : Tendsto (fun n => max (-b n) 0) atTop (𝓝 0)
  negAB : Tendsto (fun n => max (-(a n*b n)) 0) atTop (𝓝 0)
  crossSoft : Tendsto (fun n => p n*crossMean (X n)) atTop (𝓝 0)
  poleErrorA : Tendsto (fun n => p n*poleA (X n)+a n*s n) atTop (𝓝 0)
  poleErrorB : Tendsto (fun n => p n*poleB (X n)+b n*s n) atTop (𝓝 0)
  crossHard : Tendsto (fun n => K n*crossMean (X n) - K n/p n^2*(a n*b n)) atTop (𝓝 0)

/-- Uniform liminf including finite-depth, escaping, and alternating subsequences. -/
theorem critical_lower {X : ℕ → Config} {p K a b s : ℕ → ℝ} {c w z : ℝ}
    (hw : 0 ≤ w) (h : CriticalData X p K a b s c) (hz : z < FiveScale.criticalValue c w) :
    ∀ᶠ n in atTop, z < FiveScale.total .gaussian .gaussian (p n) (K n) w (X n) := by
  let A (n : ℕ) := s n*max (a n) 0
  let B (n : ℕ) := s n*max (b n) 0
  let u (n : ℕ) := -(p n*crossMean (X n))
  let v (n : ℕ) := -(p n*poleA (X n)+a n*s n)
  let y (n : ℕ) := -(p n*poleB (X n)+b n*s n)
  let t (n : ℕ) := c*A n*B n - K n*crossMean (X n)
  obtain ⟨C,hC⟩ := h.bound
  have hcs : Tendsto (fun n => c*s n*s n) atTop (𝓝 c) := by
    simpa using ((tendsto_const_nhds (x := c)).mul h.scale).mul h.scale
  have hd : Tendsto (fun n => c*s n*s n-K n/p n^2) atTop (𝓝 0) := by
    simpa using hcs.sub h.ratio
  have hprod := zero_times_bounded hd hC
  have hclip := clipped_product h.negA h.negB h.negAB
  have ht : Tendsto t atTop (𝓝 0) := by
    convert ((hcs.mul hclip).add hprod).sub h.crossHard using 1
    · ext n
      dsimp [t,A,B]
      ring
    · ring
  let M (n : ℕ) := factor (u n) (v n) (y n) (t n)
  have hM : Tendsto M atTop (𝓝 1) := factor_to_one
    (by simpa [u] using h.crossSoft.neg) (by simpa [v] using h.poleErrorA.neg)
    (by simpa [y] using h.poleErrorB.neg) ht
  have hL : Tendsto (fun n => FiveScale.criticalValue c w / M n) atTop
      (𝓝 (FiveScale.criticalValue c w)) := by
    simpa using (tendsto_const_nhds (x := FiveScale.criticalValue c w)).div hM one_ne_zero
  filter_upwards [hL.eventually_const_lt hz,h.scale.eventually_const_lt (show (0:ℝ)<1 by norm_num)]
    with n hn hs
  apply hn.trans_le
  apply (div_le_iff₀ (show 0<M n from (exp_pos _).trans_le
    ((le_max_left ..).trans (le_max_left ..)))).2
  rw [mul_comm]
  apply critical_comparison (A := A n) (B := B n) hw
    (mul_nonneg hs.le (le_max_right ..)) (mul_nonneg hs.le (le_max_right ..))
  · dsimp [u]; linarith
  · dsimp [A,v]; linarith only [mul_le_mul_of_nonneg_left (le_max_left (a n) 0) hs.le]
  · dsimp [B,y]; linarith only [mul_le_mul_of_nonneg_left (le_max_left (b n) 0) hs.le]
  · dsimp [t]; linarith

private theorem two_cross_lower {p K m : ℝ} (hp : 0 ≤ p) (hK : p ≤ K) :
    -(max (-(K*m)) 0) ≤ p*m ∧ -(max (-(K*m)) 0) ≤ K*m := by
  have hc := le_max_left (-(K*m)) 0
  have hz := le_max_right (-(K*m)) 0
  constructor
  · rcases le_total 0 m with hm|hm
    · linarith only [hz,mul_nonneg hp hm]
    · linarith only [hc,mul_le_mul_of_nonpos_right hK hm]
  · linarith

private theorem endpoint_cross_bound (X : Config) {p K w : ℝ} (hw : 0≤w)
    (hp : 0 ≤ p) (hK : p ≤ K) :
    (4+4*w)*exp (-(max (-(K*crossMean X)) 0)) +
    2*exp (max (p*poleA X) (p*poleB X)) ≤ FiveScale.total .gaussian .gaussian p K w X := by
  obtain ⟨hs,hh⟩ := two_cross_lower (m := crossMean X) hp hK
  apply le_trans _ (gaussian_support p K hw X)
  unfold support
  have h₁ := exp_le_exp.mpr hs
  have h₂ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hh) hw
  rcases le_total (p*poleA X) (p*poleB X) with hab|hab
  · rw [max_eq_right hab]
    linarith only [h₁,h₂,exp_pos (p*poleA X)]
  · rw [max_eq_left hab]
    linarith only [h₁,h₂,exp_pos (p*poleB X)]

/-- The four mixed pairs at both scales suffice at the lower endpoint. -/
theorem subcritical_lower {X : ℕ → Config} {p K : ℕ → ℝ} {w z : ℝ} (hw : 0 ≤ w)
    (hp : ∀ᶠ n in atTop, 0 ≤ p n) (hK : ∀ᶠ n in atTop, p n ≤ K n)
    (hm : Tendsto (fun n => max (-(K n*crossMean (X n))) 0) atTop (𝓝 0))
    (hz : z < 4+4*w) :
    ∀ᶠ n in atTop, z < FiveScale.total .gaussian .gaussian (p n) (K n) w (X n) := by
  have hL : Tendsto (fun n => (4+4*w)*exp (-(max (-(K n*crossMean (X n))) 0))) atTop
      (𝓝 (4+4*w)) := by simpa using
        (Real.continuous_exp.continuousAt.tendsto.comp hm.neg).const_mul (4+4*w)
  filter_upwards [hp,hK,hL.eventually_const_lt hz] with n hpn hKn hn
  apply hn.trans_le
  linarith only [endpoint_cross_bound (X n) hw hpn hKn,
    exp_pos (max (p n*poleA (X n)) (p n*poleB (X n)))]

private theorem one_small (a b : ℝ) : |a| ≤ sqrt |a*b| ∨ |b| ≤ sqrt |a*b| := by
  rcases le_total |a| |b| with h|h
  · left
    apply Real.le_sqrt_of_sq_le
    rw [abs_mul,sq]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  · right
    apply Real.le_sqrt_of_sq_le
    rw [abs_mul,sq]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

private theorem pole_floor (P Q a b s : ℝ) :
    -(|s| * sqrt |a*b| + max |P+a*s| |Q+b*s|) ≤ max P Q := by
  rcases one_small a b with h|h
  · apply le_trans _ (le_max_left ..)
    have h₁ := (neg_abs_le (P+a*s))
    have h₂ := le_abs_self (a*s)
    rw [abs_mul] at h₂
    linarith only [h₁,h₂,le_max_left |P+a*s| |Q+b*s|,
      mul_le_mul_of_nonneg_right h (abs_nonneg s)]
  · apply le_trans _ (le_max_right ..)
    have h₁ := (neg_abs_le (Q+b*s))
    have h₂ := le_abs_self (b*s)
    rw [abs_mul] at h₂
    linarith only [h₁,h₂,le_max_right |P+a*s| |Q+b*s|,
      mul_le_mul_of_nonneg_right h (abs_nonneg s)]

/-- At the upper endpoint the bounded hard product forces one shallow pair,
without choosing the shallow pair consistently along the sequence. -/
theorem supercritical_lower {X : ℕ → Config} {p K a b s : ℕ → ℝ} {w z : ℝ}
    (hw : 0 ≤ w) (hp : ∀ᶠ n in atTop, 0 ≤ p n) (hK : ∀ᶠ n in atTop, p n ≤ K n)
    (hr : Tendsto (fun n => K n/p n^2) atTop atTop)
    (hb : ∃ C : ℝ, ∀ᶠ n in atTop, |(K n/p n^2)*(a n*b n)| ≤ C)
    (hs : Tendsto s atTop (𝓝 1))
    (hA : Tendsto (fun n => p n*poleA (X n)+a n*s n) atTop (𝓝 0))
    (hB : Tendsto (fun n => p n*poleB (X n)+b n*s n) atTop (𝓝 0))
    (hm : Tendsto (fun n => max (-(K n*crossMean (X n))) 0) atTop (𝓝 0))
    (hz : z < 6+4*w) :
    ∀ᶠ n in atTop, z < FiveScale.total .gaussian .gaussian (p n) (K n) w (X n) := by
  obtain ⟨C,hC⟩ := hb
  have ht := zero_times_bounded (tendsto_inv_atTop_zero.comp hr) hC
  have hab : Tendsto (fun n => a n*b n) atTop (𝓝 0) := by
    apply ht.congr'
    filter_upwards [hr.eventually (eventually_gt_atTop (0:ℝ))] with n hn
    exact inv_mul_cancel_left₀ (ne_of_gt hn) _
  let d (n : ℕ) := -(|s n| * sqrt |a n*b n| +
    max |p n*poleA (X n)+a n*s n| |p n*poleB (X n)+b n*s n|)
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa [d] using ((hs.abs.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hab.abs)).add
      (hA.abs.max hB.abs)).neg
  have hL : Tendsto (fun n => (4+4*w)*exp (-(max (-(K n*crossMean (X n))) 0))+2*exp (d n))
      atTop (𝓝 (6+4*w)) := by
    convert ((Real.continuous_exp.continuousAt.tendsto.comp hm.neg).const_mul (4+4*w)).add
      ((Real.continuous_exp.continuousAt.tendsto.comp hd).const_mul 2) using 1
    simp
    ring
  filter_upwards [hp,hK,hL.eventually_const_lt hz] with n hpn hKn hn
  apply hn.trans_le
  apply le_trans _ (endpoint_cross_bound (X n) hw hpn hKn)
  have hf : d n ≤ max (p n*poleA (X n)) (p n*poleB (X n)) := pole_floor ..
  linarith only [exp_le_exp.mpr hf]

end
end FiveSquare

