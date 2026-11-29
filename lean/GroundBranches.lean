import GroundLimit
import ShapeDefs
import TriangleFrame

open Filter Topology Real SphereFive FiveScale FiveSquareFrame FiveGround
namespace FiveBranches
noncomputable section

abbrev Square (W : CoordinateArray) := AtSquare (config W)
abbrev Classification := ∀ W : CoordinateArray, UnitRows W → ObtuseRows W →
  ∃ σ : Equiv.Perm (Fin 5), FiveShapes.Tri (W ∘ σ) ∨ Square (W ∘ σ)

private theorem square_of_patch {p K : ℕ → ℝ} {w L : ℝ}
    (hw : 0<w) (hK : Tendsto K atTop atTop)
    (localLower : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (X : ℕ → Config) (C : ℝ), 0≤C →
      FiveSquarePatch.Patch X (K ∘ φ) (x ∘ X) (y ∘ X) (S ∘ X) (z ∘ X) C →
      ∀ u<L, ∀ᶠ n in atTop, u<total .gaussian .gaussian (p (φ n)) (K (φ n)) w (X n)) :
    BranchLower Square p K w L := by
  intro φ hφ X B hX hE W _ _ hcoord hQ u hu
  let C := max (Real.log (B/w)) 0
  have hC : 0≤C := le_max_right .. 
  have hkt := hK.comp hφ.tendsto_atTop
  have hcap : ∀ᶠ n in atTop, ∀ g ∈ pairProducts (X n), g≤C/K (φ n) := by
    filter_upwards [hkt.eventually_gt_atTop 0] with n hn
    intro g hg
    apply (correlation_bound .gaussian .gaussian hn hw (hX n) (hE n) hg).trans
    exact div_le_div_of_nonneg_right (le_max_left ..) hn.le
  exact localLower φ hφ X C hC (square_bounds hC hkt hcoord hQ hX hcap) u hu

private theorem triangle_slow {p K : ℕ → ℝ} {w L : ℝ} (hw : 0<w) (hL : L≤6+4*w)
    (hK : Tendsto K atTop atTop) (hp : Tendsto p atTop atTop)
    (hr : Tendsto (fun n => p n/K n) atTop (𝓝 0)) :
    BranchLower FiveShapes.Tri p K w L := by
  intro φ hφ X B hX hE W _ _ hcoord hQ u hu
  obtain ⟨a,ha,hs,hc,hy,hn,hpole,hab,ho⟩ := hQ
  have hconv i j : Tendsto (fun n => coordinates (X n) i j) atTop (𝓝 (coordinates (config W) i j)) := by
    simpa using hcoord i j
  obtain ⟨d,hd,he⟩ := FiveTriangleFrame.triangleCritical hconv ha hs hc hy hn hpole hab ho
    (hK.comp hφ.tendsto_atTop) ((hp.comp hφ.tendsto_atTop).eventually_ge_atTop 0)
    (hr.comp hφ.tendsto_atTop) .gaussian .gaussian hw (Eventually.of_forall hX) (Eventually.of_forall hE)
  filter_upwards [he] with n hn
  dsimp only [Function.comp_def] at hn
  linarith only [hn,hd,hu,hL]

private theorem triangle_comparable {p K : ℕ → ℝ} {w : ℝ} (hw : 0<w)
    (hK : Tendsto K atTop atTop) (hp : Tendsto p atTop atTop)
    (ho : ∀ᶠ n in atTop, p n≤K n) :
    BranchLower FiveShapes.Tri p K w (4+4*w) := by
  intro φ hφ X B hX hE W _ _ hcoord hQ u hu
  obtain ⟨a,ha,hs,hc,hy,hn,hpole,hab,hort⟩ := hQ
  have hconv i j : Tendsto (fun n => coordinates (X n) i j) atTop (𝓝 (coordinates (config W) i j)) := by
    simpa using hcoord i j
  obtain ⟨d,hd,he⟩ := FiveTriangleFrame.triangleSubcritical hconv ha hs hc hy hn hpole hab hort
    (hK.comp hφ.tendsto_atTop) (hp.comp hφ.tendsto_atTop) (hφ.tendsto_atTop.eventually ho)
    .gaussian .gaussian hw (Eventually.of_forall hX) (Eventually.of_forall hE)
  filter_upwards [he] with n hn
  dsimp only [Function.comp_def] at hn
  linarith only [hn,hd,hu]

private theorem scales {p K : ℕ → ℝ} (hp : Tendsto p atTop atTop)
    (hr : Tendsto (fun n => K n/p n) atTop atTop) :
    Tendsto K atTop atTop ∧ Tendsto (fun n => p n/K n) atTop (𝓝 0) := by
  constructor
  · apply (hr.atTop_mul_atTop₀ hp).congr'
    filter_upwards [hp.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  · simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp hr

theorem critical_of_classification (classification : Classification) (q r : Kernel)
    {p K : ℕ → ℝ} {w c : ℝ} (hw : 0<w) (hp : Tendsto p atTop atTop) (hc : 0<c)
    (hr : Tendsto (fun n => K n/p n^2) atTop (𝓝 c)) :
    Tendsto (fun n => minimumEnergy q r (p n) (K n) w) atTop (𝓝 (criticalValue c w)) := by
  have hR : Tendsto (fun n => K n/p n) atTop atTop := by
    apply (hr.pos_mul_atTop hc hp).congr'
    filter_upwards [hp.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  obtain ⟨hK,hs⟩ := scales hp hR
  apply critical_limit q r hw.le hp hc hr
  apply extraction_of_two_branches hw hK classification
    (triangle_slow hw (criticalValue_le_boundary _ hw.le) hK hp hs)
  apply square_of_patch hw hK
  intro φ hφ X C hC hpatch u hu
  exact FiveSquarePatch.critical hpatch hC hw.le hc (hp.comp hφ.tendsto_atTop)
    (hr.comp hφ.tendsto_atTop) hu

theorem subcritical_of_classification (classification : Classification) (q r : Kernel)
    {p K : ℕ → ℝ} {w : ℝ} (hw : 0<w) (hp : Tendsto p atTop atTop)
    (ho : ∀ᶠ n in atTop, p n≤K n) (hr : Tendsto (fun n => K n/p n^2) atTop (𝓝 0)) :
    Tendsto (fun n => minimumEnergy q r (p n) (K n) w) atTop (𝓝 (4+4*w)) := by
  have hK := tendsto_atTop_mono' atTop ho hp
  apply subcritical_limit q r hw.le hp ho hr
  apply extraction_of_two_branches hw hK classification (triangle_comparable hw hK hp ho)
  apply square_of_patch hw hK
  intro φ hφ X C hC hpatch u hu
  exact FiveSquarePatch.subcritical hpatch hC hw.le (hp.comp hφ.tendsto_atTop)
    (hφ.tendsto_atTop.eventually ho) hu

theorem supercritical_of_classification (classification : Classification) (q r : Kernel)
    {p K : ℕ → ℝ} {w : ℝ} (hw : 0<w) (hp : Tendsto p atTop atTop)
    (ho : ∀ᶠ n in atTop, p n≤K n) (hr : Tendsto (fun n => K n/p n^2) atTop atTop) :
    Tendsto (fun n => minimumEnergy q r (p n) (K n) w) atTop (𝓝 (6+4*w)) := by
  have hR : Tendsto (fun n => K n/p n) atTop atTop := by
    apply (hr.atTop_mul_atTop₀ hp).congr'
    filter_upwards [hp.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  obtain ⟨hK,hs⟩ := scales hp hR
  apply supercritical_limit q r hw.le hp ho hr
  apply extraction_of_two_branches hw hK classification (triangle_slow hw le_rfl hK hp hs)
  apply square_of_patch hw hK
  intro φ hφ X C hC hpatch u hu
  exact FiveSquarePatch.supercritical hpatch hC hw.le (hp.comp hφ.tendsto_atTop)
    (hφ.tendsto_atTop.eventually ho) (hr.comp hφ.tendsto_atTop) hu

end
end FiveBranches

#print axioms FiveBranches.critical_of_classification
#print axioms FiveBranches.subcritical_of_classification
#print axioms FiveBranches.supercritical_of_classification

