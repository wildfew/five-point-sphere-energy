import EndpointRecovery

open Filter Topology Real SphereFive
namespace FiveScale
noncomputable section

def minimumEnergy (q r : Kernel) (p K w : ℝ) : ℝ :=
  sInf {v | ∃ X : Config, onSphereDistinct X ∧ v = total q r p K w X}

theorem energy_nonneg (q : Kernel) (p : ℝ) (X : Config) :
    0 ≤ energy (q.cost p) X := by
  apply List.sum_nonneg
  intro v hv
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hv
  exact (exp_pos _).le

theorem minimum_le (q r : Kernel) (p K : ℝ) {w : ℝ} (hw : 0 ≤ w)
    {X : Config} (hX : onSphereDistinct X) : minimumEnergy q r p K w ≤ total q r p K w X := by
  unfold minimumEnergy
  apply csInf_le _ (show total q r p K w X ∈ {v | ∃ Y : Config, onSphereDistinct Y ∧ v = total q r p K w Y} from ⟨X,hX,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨Y,_,rfl⟩
  exact add_nonneg (energy_nonneg _ _ _) (mul_nonneg hw (energy_nonneg _ _ _))

def profile (c w a b : ℝ) : ℝ := 4+2*exp (-a)+2*exp (-b)+4*w*exp (c*a*b)
def criticalValue (c w : ℝ) : ℝ :=
  sInf {v | ∃ a ≥ (0:ℝ), ∃ b ≥ (0:ℝ), v = profile c w a b}

private theorem upper_of_trial {p K : ℕ → ℝ} {q r : Kernel} {w v z : ℝ} (hw : 0 ≤ w)
    {X : ℕ → Config} (h : ∀ᶠ n in atTop, onSphereDistinct (X n))
    (hE : Tendsto (fun n => total q r (p n) (K n) w (X n)) atTop (𝓝 v)) (hz : v<z) :
    ∀ᶠ n in atTop, minimumEnergy q r (p n) (K n) w < z := by
  filter_upwards [h, hE.eventually_lt_const hz] with n hn he
  exact lt_of_le_of_lt (minimum_le _ _ _ _ hw hn) he

/-- Upper bound for the infimum over every five-point configuration, including zero limiting depths. -/
theorem critical_upper (q r : Kernel) {p K : ℕ → ℝ} {w c z : ℝ} (hw : 0 ≤ w)
    (hp : Tendsto p atTop atTop) (hc : 0<c)
    (hr : Tendsto (fun n => K n / p n^2) atTop (𝓝 c)) (hz : criticalValue c w < z) :
    ∀ᶠ n in atTop, minimumEnergy q r (p n) (K n) w < z := by
  have hex : ∃ a ≥ (0:ℝ), ∃ b ≥ (0:ℝ), profile c w a b < z := by
    by_contra! h
    have := le_csInf (s := {v | ∃ a ≥ (0:ℝ), ∃ b ≥ (0:ℝ), v = profile c w a b})
      ⟨_,0,le_rfl,0,le_rfl,rfl⟩ (a := z) (by rintro _ ⟨a,ha,b,hb,rfl⟩; exact h a ha b hb)
    exact (not_le_of_gt hz) this
  obtain ⟨a,ha,b,hb,hab⟩ := hex
  have hh : Continuous (fun t : ℝ => profile c w (a+t) (b+t)) := by
    unfold profile
    fun_prop
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), profile c w (a+t) (b+t) < z :=
    (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const
      (by simpa using hab)
  have hpz : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  obtain ⟨t,htpos,htz⟩ := (hpz.and ht).exists
  obtain ⟨hX,hE⟩ := critical_recovery q r w hp hc hr (by linarith : 0<a+t) (by linarith : 0<b+t)
  exact upper_of_trial hw hX hE htz

theorem subcritical_upper (q r : Kernel) {p K : ℕ → ℝ} {w z : ℝ} (hw : 0 ≤ w)
    (hp : Tendsto p atTop atTop) (ho : ∀ᶠ n in atTop, p n ≤ K n)
    (hr : Tendsto (fun n => K n / p n^2) atTop (𝓝 0)) (hz : 4+4*w < z) :
    ∀ᶠ n in atTop, minimumEnergy q r (p n) (K n) w < z := by
  obtain ⟨_,hX,hE⟩ := subcritical_recovery q r w hp ho hr
  exact upper_of_trial hw hX hE hz

theorem supercritical_upper (q r : Kernel) {p K : ℕ → ℝ} {w z : ℝ} (hw : 0 ≤ w)
    (hp : Tendsto p atTop atTop) (ho : ∀ᶠ n in atTop, p n ≤ K n)
    (hr : Tendsto (fun n => K n / p n^2) atTop atTop) (hz : 6+4*w < z) :
    ∀ᶠ n in atTop, minimumEnergy q r (p n) (K n) w < z := by
  obtain ⟨_,hX,hE⟩ := supercritical_recovery q r w hp ho hr
  exact upper_of_trial hw hX hE hz

#print axioms critical_upper
#print axioms subcritical_upper
#print axioms supercritical_upper
end
end FiveScale

