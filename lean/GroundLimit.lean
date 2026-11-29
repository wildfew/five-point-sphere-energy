import RelabelFive
import SquareLimit

open Filter Topology Real SphereFive FiveScale
namespace FiveGround
noncomputable section

/-- Every parameter subsequence and bounded sequence of actual trial configurations has
a further subsequence attaining every strict lower threshold. -/
def LowerExtraction (p K : ℕ → ℝ) (w L : ℝ) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (X : ℕ → Config) (B : ℝ),
    (∀ n, onSphereDistinct (X n)) →
    (∀ n, total .gaussian .gaussian (p (φ n)) (K (φ n)) w (X n) ≤ B) →
    ∀ z < L, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᶠ n in atTop, z < total .gaussian .gaussian (p (φ (ψ n))) (K (φ (ψ n))) w (X (ψ n))

private theorem trial_exists (q r : Kernel) {p K w z : ℝ} (hz : minimumEnergy q r p K w < z) :
    ∃ X, onSphereDistinct X ∧ total q r p K w X < z := by
  by_contra! hn
  have hv : onSphereDistinct (latitudes 0 0) := valid _ _ (by norm_num) (by norm_num)
  have h : z ≤ minimumEnergy q r p K w := by
    apply le_csInf (s := {v | ∃ X : Config, onSphereDistinct X ∧ v=total q r p K w X})
      ⟨_,latitudes 0 0,hv,rfl⟩
    rintro _ ⟨X,hX,rfl⟩
    exact hn X hX
  exact (not_lt_of_ge h) hz

/-- The argument uses approximate minimizers and does not assume finite-scale attainment. -/
theorem gaussian_minimum_lower {p K : ℕ → ℝ} {w L z : ℝ}
    (h : LowerExtraction p K w L) (hz : z<L) :
    ∀ᶠ n in atTop, z < minimumEnergy .gaussian .gaussian (p n) (K n) w := by
  by_contra hh
  obtain ⟨u,hzu,huL⟩ := exists_between hz
  have hf : ∃ᶠ n in atTop, minimumEnergy .gaussian .gaussian (p n) (K n) w ≤ z := by
    simpa [Filter.Frequently,not_le] using hh
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop hf
  choose X hX hE using fun n => trial_exists Kernel.gaussian Kernel.gaussian ((hbad n).trans_lt hzu)
  obtain ⟨ψ,_,he⟩ := h φ hφ X u hX (fun n => (hE n).le) u huL
  obtain ⟨n,hn⟩ := he.exists
  exact (not_lt_of_ge (hE (ψ n)).le) hn

theorem minimum_gaussian_le (q r : Kernel) {p K w : ℝ}
    (hp : 0≤p) (hK : 0≤K) (hw : 0≤w) :
    minimumEnergy .gaussian .gaussian p K w ≤ minimumEnergy q r p K w := by
  have hv : onSphereDistinct (latitudes 0 0) := valid _ _ (by norm_num) (by norm_num)
  apply le_csInf (s := {v | ∃ X : Config, onSphereDistinct X ∧ v=total q r p K w X})
    ⟨_,latitudes 0 0,hv,rfl⟩
  rintro _ ⟨X,hX,rfl⟩
  apply (minimum_le .gaussian .gaussian p K hw hX).trans
  exact add_le_add (energy_dominates_gaussian q hp hX)
    (mul_le_mul_of_nonneg_left (energy_dominates_gaussian r hK hX) hw)

private theorem ground_tendsto (q r : Kernel) {p K : ℕ → ℝ} {w L : ℝ} (hw : 0≤w)
    (hp : ∀ᶠ n in atTop, 0≤p n) (hK : ∀ᶠ n in atTop, 0≤K n) (h : LowerExtraction p K w L)
    (hu : ∀ u>L, ∀ᶠ n in atTop, minimumEnergy q r (p n) (K n) w < u) :
    Tendsto (fun n => minimumEnergy q r (p n) (K n) w) atTop (𝓝 L) := by
  apply tendsto_order.mpr ⟨?_,hu⟩
  intro z hz
  filter_upwards [gaussian_minimum_lower h hz,hp,hK] with n hn hpn hKn
  exact hn.trans_le (minimum_gaussian_le q r hpn hKn hw)

theorem critical_limit (q r : Kernel) {p K : ℕ → ℝ} {c w : ℝ} (hw : 0≤w)
    (hp : Tendsto p atTop atTop) (hc : 0<c)
    (hr : Tendsto (fun n => K n/p n^2) atTop (𝓝 c))
    (h : LowerExtraction p K w (criticalValue c w)) :
    Tendsto (fun n => minimumEnergy q r (p n) (K n) w) atTop (𝓝 (criticalValue c w)) := by
  have hk : ∀ᶠ n in atTop, 0≤K n := by
    filter_upwards [hp.eventually_gt_atTop 0,hr.eventually_const_lt hc] with n h₁ h₂
    exact ((div_pos_iff_of_pos_right (sq_pos_of_pos h₁)).mp h₂).le
  exact ground_tendsto q r hw (hp.eventually_ge_atTop 0) hk h
    (fun _ => critical_upper q r hw hp hc hr)

theorem subcritical_limit (q r : Kernel) {p K : ℕ → ℝ} {w : ℝ} (hw : 0≤w)
    (hp : Tendsto p atTop atTop) (ho : ∀ᶠ n in atTop, p n ≤ K n)
    (hr : Tendsto (fun n => K n/p n^2) atTop (𝓝 0))
    (h : LowerExtraction p K w (4+4*w)) :
    Tendsto (fun n => minimumEnergy q r (p n) (K n) w) atTop (𝓝 (4+4*w)) := by
  have hk := tendsto_atTop_mono' atTop ho hp
  exact ground_tendsto q r hw (hp.eventually_ge_atTop 0) (hk.eventually_ge_atTop 0) h
    (fun _ => subcritical_upper q r hw hp ho hr)

theorem supercritical_limit (q r : Kernel) {p K : ℕ → ℝ} {w : ℝ} (hw : 0≤w)
    (hp : Tendsto p atTop atTop) (ho : ∀ᶠ n in atTop, p n ≤ K n)
    (hr : Tendsto (fun n => K n/p n^2) atTop atTop)
    (h : LowerExtraction p K w (6+4*w)) :
    Tendsto (fun n => minimumEnergy q r (p n) (K n) w) atTop (𝓝 (6+4*w)) := by
  have hk := tendsto_atTop_mono' atTop ho hp
  exact ground_tendsto q r hw (hp.eventually_ge_atTop 0) (hk.eventually_ge_atTop 0) h
    (fun _ => supercritical_upper q r hw hp ho hr)

theorem criticalValue_le_boundary (c : ℝ) {w : ℝ} (hw : 0≤w) :
    criticalValue c w ≤ 6+4*w := by
  have he : Tendsto (fun a : ℝ => exp (-a)) atTop (𝓝 0) := tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hL : Tendsto (fun a : ℝ => profile c w a 0) atTop (𝓝 (6+4*w)) := by
    convert ((tendsto_const_nhds (x := (4:ℝ))).add (he.const_mul 2)).add_const (2+4*w) using 1
    · ext a
      simp [profile]
      ring
    · ring
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hL
  filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
  exact FiveSquare.critical_le hw ha le_rfl

abbrev CoordinateArray := Fin 5 → Fin 3 → ℝ
def UnitRows (W : CoordinateArray) := ∀ i, ∑ j, (W i j)^2=1
def ObtuseRows (W : CoordinateArray) := ∀ i l, i≠l → (∑ j, W i j*W l j)≤0

/-- A local result only for sequences already known to converge to a labeled limiting shape. -/
def BranchLower (G : CoordinateArray → Prop) (p K : ℕ → ℝ) (w L : ℝ) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (X : ℕ → Config) (B : ℝ),
    (∀ n, onSphereDistinct (X n)) →
    (∀ n, total .gaussian .gaussian (p (φ n)) (K (φ n)) w (X n) ≤ B) →
    ∀ W : CoordinateArray, UnitRows W → ObtuseRows W →
    (∀ i j, Tendsto (fun n => coordinates (X n) i j) atTop (𝓝 (W i j))) → G W →
    ∀ z<L, ∀ᶠ n in atTop, z<total .gaussian .gaussian (p (φ n)) (K (φ n)) w (X n)

/-- Extract compact coordinates and classify their limiting Gram matrix. One fixed relabeling
suffices on the extracted sequence. Permutation invariance transfers each local energy bound. -/
theorem extraction_of_two_branches {p K : ℕ → ℝ} {w L : ℝ} (hw : 0<w)
    (hK : Tendsto K atTop atTop) {triangle square : CoordinateArray → Prop}
    (classification : ∀ W, UnitRows W → ObtuseRows W →
      ∃ σ : Equiv.Perm (Fin 5), triangle (W ∘ σ) ∨ square (W ∘ σ))
    (ht : BranchLower triangle p K w L) (hs : BranchLower square p K w L) :
    LowerExtraction p K w L := by
  intro φ hφ X B hX hE z hz
  obtain ⟨W,ψ,hψ,hconv,hu,ho⟩ := compact_gram .gaussian .gaussian hw
    (hK.comp hφ.tendsto_atTop) hX hE
  obtain ⟨σ,hcases⟩ := classification W hu ho
  let Y (n : ℕ) := relabel (X (ψ n)) σ
  have hyv n : onSphereDistinct (Y n) := relabel_valid (hX (ψ n)) σ
  have he n : total .gaussian .gaussian (p ((φ ∘ ψ) n)) (K ((φ ∘ ψ) n)) w (Y n) ≤ B := by
    simpa [Y,relabel_total] using hE (ψ n)
  have hyc (i j) : Tendsto (fun n => coordinates (Y n) i j) atTop (𝓝 ((W ∘ σ) i j)) := by
    simpa [Y,coordinates] using hconv (σ i) j
  have hunit : UnitRows (W ∘ σ) := fun i => hu (σ i)
  have hobtuse : ObtuseRows (W ∘ σ) := fun i j hij => ho (σ i) (σ j) (σ.injective.ne hij)
  refine ⟨ψ,hψ,?_⟩
  rcases hcases with h|h
  · simpa [Y,relabel_total] using ht (φ ∘ ψ) (hφ.comp hψ) Y B hyv he
      (W ∘ σ) hunit hobtuse hyc h z hz
  · simpa [Y,relabel_total] using hs (φ ∘ ψ) (hφ.comp hψ) Y B hyv he
      (W ∘ σ) hunit hobtuse hyc h z hz

end
end FiveGround

#print axioms FiveGround.extraction_of_two_branches
#print axioms FiveGround.critical_limit
#print axioms FiveGround.subcritical_limit
#print axioms FiveGround.supercritical_limit
#print axioms FiveGround.criticalValue_le_boundary

