import SquareFrame
import Mathlib.Topology.Order.Compact

open Filter Topology SphereFive FiveScale FiveSquareFrame Real

namespace FiveAttainment
noncomputable section

private def gramEntry (W : Array5) (i j : Fin 5) := dot (vector W i) (vector W j)

private theorem gram_continuous (i j : Fin 5) : Continuous (fun W => gramEntry W i j) := by
  unfold gramEntry vector dot
  fun_prop

private def cube := Set.univ.pi (fun _ : Fin 5 => Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1:ℝ) 1))

private def admissible (G : ℝ) : Set Array5 :=
  cube ∩ (⋂ i : Fin 5, {W | gramEntry W i i=1}) ∩
    (⋂ i : Fin 5, ⋂ j : Fin 5, ⋂ (_ : i≠j), {W | gramEntry W i j≤G})

private theorem compact_admissible (G : ℝ) : IsCompact (admissible G) := by
  have H : IsCompact cube := isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  exact (H.inter_right (isClosed_iInter (fun i => isClosed_eq (gram_continuous i i) continuous_const))).inter_right
    (isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter (fun _ => isClosed_le (gram_continuous i j) continuous_const))))

private theorem atCoordinates (X : Config) (i : Fin 5) : vector (coordinates X) i = point X i := by
  unfold vector coordinates coord
  cases point X i
  rfl

private theorem includes {G : ℝ} {X : Config} (hv : onSphereDistinct X)
    (hh : ∀ i j : Fin 5, i≠j → dot (point X i) (point X j)≤G) :
    coordinates X ∈ admissible G := by
  simp only [admissible,Set.mem_inter_iff,Set.mem_iInter,Set.mem_setOf_eq,gramEntry,atCoordinates]
  refine ⟨⟨?_,unit_point hv⟩,hh⟩
  intro i _ j _
  let v := point X i
  have H := unit_point hv i
  change v.x*v.x+v.y*v.y+v.z*v.z = 1 at H
  change -1 ≤ coord v j ∧ coord v j ≤ 1
  fin_cases j <;> simp [coord] <;> constructor <;> nlinarith [sq_nonneg v.x,sq_nonneg v.y,sq_nonneg v.z]

private theorem correlations {W : Array5} {G : ℝ} (h : W∈admissible G) :
    ∀ t ∈ pairProducts (config W), t≤G := by
  simp only [admissible,Set.mem_inter_iff,Set.mem_iInter,Set.mem_setOf_eq] at h
  have hh (i j : Fin 5) (ne : i≠j) : dot (vector W i) (vector W j)≤G := h.2 i j ne
  simp [pairProducts,config,hh]

private theorem valid_config {W : Array5} {G : ℝ} (h : W∈admissible G) (hG : G<1) :
    onSphereDistinct (config W) := by
  have hg := correlations h
  simp only [admissible,Set.mem_inter_iff,Set.mem_iInter,Set.mem_setOf_eq] at h
  have hh (i : Fin 5) : dot (vector W i) (vector W i)=1 := h.1.2 i
  exact ⟨by simp [squaredNorms,config,hh],fun g gh => (hg g gh).trans_lt hG⟩

private theorem cost_continuous_cut (q : Kernel) (p : ℝ) {G : ℝ} (h : G<1) :
    Continuous (fun g => q.cost p (min g G)) := by
  have hm : Continuous (fun g : ℝ => min g G) := continuous_id.min continuous_const
  cases q with
  | gaussian =>
    exact Real.continuous_exp.comp (continuous_const.mul hm)
  | riesz =>
    have hd : Continuous (fun g : ℝ => 1-min g G) := continuous_const.sub hm
    have hl : Continuous (fun g : ℝ => Real.log (1-min g G)) :=
      hd.log (fun g => ne_of_gt (sub_pos.mpr ((min_le_right g G).trans_lt h)))
    exact Real.continuous_exp.comp (continuous_const.mul hl.neg)

private theorem energy_continuous (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun W : Array5 => energy f (config W)) := by
  simp only [energy,pairProducts,config,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  change Continuous (fun W => f (gramEntry W 0 1)+(f (gramEntry W 0 2)+(f (gramEntry W 0 3)+
    (f (gramEntry W 0 4)+(f (gramEntry W 1 2)+(f (gramEntry W 1 3)+(f (gramEntry W 1 4)+
    (f (gramEntry W 2 3)+(f (gramEntry W 2 4)+(f (gramEntry W 3 4)+0))))))))))
  repeat' first | apply Continuous.add | exact hf.comp (gram_continuous _ _) | exact continuous_const

private theorem energy_uncut {X : Config} {G : ℝ} (h : ∀ g∈pairProducts X,g≤G) (f : ℝ → ℝ) :
    energy (fun g => f (min g G)) X = energy f X := by
  unfold energy
  congr 1
  exact List.map_congr_left (fun g hg => by rw [min_eq_left (h g hg)])

private theorem total_continuousOn (q r : Kernel) (p K w : ℝ) {G : ℝ} (hG : G<1) :
    ContinuousOn (fun W => total q r p K w (config W)) (admissible G) := by
  have h := (energy_continuous _ (cost_continuous_cut q p hG)).add
    ((continuous_const (y := w)).mul (energy_continuous _ (cost_continuous_cut r K hG)))
  apply h.continuousOn.congr
  intro W hW
  dsimp only
  rw [energy_uncut (correlations hW),energy_uncut (correlations hW)]
  rfl

/-- A single trial below the hard cost of a collision suffices. In particular
this also covers mixed Gaussian and normalized Riesz costs, in either order. -/
theorem attained_of_trial (q r : Kernel) {p K w : ℝ} (hK : 0<K) (hw : 0<w)
    {T : Config} (hT : onSphereDistinct T) (htrial : total q r p K w T < w*exp K) :
    ∃ X : Config, onSphereDistinct X ∧ total q r p K w X = minimumEnergy q r p K w := by
  let E := total q r p K w T
  let B := (E+w*exp K)/2
  have hE : 0≤E := add_nonneg (energy_nonneg _ _ _) (mul_nonneg hw.le (energy_nonneg _ _ _))
  have hEB : E<B := by dsimp only [B,E]; linarith only [htrial]
  have hB : B<w*exp K := by dsimp only [B,E]; linarith only [htrial]
  let G := log (B/w)/K
  have hG : G<1 := by
    have hh : log (B/w)<K := (Real.log_lt_iff_lt_exp (div_pos (hE.trans_lt hEB) hw)).mpr
      ((div_lt_iff₀ hw).mpr (by simpa [mul_comm] using hB))
    exact (div_lt_iff₀ hK).mpr (by simpa using hh)
  have mem {Y : Config} (hv : onSphereDistinct Y) (hy : total q r p K w Y ≤ B) :
      coordinates Y∈admissible G :=
    includes hv (fun _ _ ne => correlation_bound q r hK hw hv hy (pair_mem ne))
  obtain ⟨W,hW,hmin⟩ := (compact_admissible G).exists_isMinOn ⟨_,mem hT hEB.le⟩
    (total_continuousOn q r p K w hG)
  have hvalid := valid_config hW hG
  have hbest (Y) (hv : onSphereDistinct Y) : total q r p K w (config W) ≤ total q r p K w Y := by
    by_cases hY : total q r p K w Y ≤ B
    · simpa only [reconstruct] using hmin (mem hv hY)
    · have ht : total q r p K w (config W) ≤ E := by simpa only [reconstruct,E] using hmin (mem hT hEB.le)
      exact ht.trans (hEB.le.trans (le_of_not_ge hY))
  refine ⟨config W,hvalid,le_antisymm ?_ (minimum_le _ _ _ _ hw.le hvalid)⟩
  apply le_csInf (s := {v | ∃ X : Config, onSphereDistinct X ∧ v=total q r p K w X})
    ⟨_,T,hT,rfl⟩
  rintro y ⟨Y,hY,rfl⟩
  exact hbest Y hY

/-- An explicit sufficient bound, independent of the two kernel choices. -/
theorem attained_of_large (q r : Kernel) {p K w : ℝ} (hp : 0≤p) (hK : 0<K) (hw : 0<w)
    (h : 10*(1+w)<w*exp K) :
    ∃ X : Config, onSphereDistinct X ∧ total q r p K w X = minimumEnergy q r p K w := by
  have upper (q' : Kernel) (t : ℝ) (ht : 0≤t) : energy (q'.cost t) (latitudes 0 0) ≤ 10 := by
    have he0 : q'.cost t 0=1 := by cases q' <;> simp [Kernel.cost,Kernel.logProfile]
    have he1 : q'.cost t (-1) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      apply mul_nonpos_of_nonneg_of_nonpos ht
      cases q' with
      | gaussian => norm_num [Kernel.logProfile]
      | riesz =>
        change -Real.log (1-(-1:ℝ)) ≤ 0
        exact neg_nonpos.mpr (Real.log_nonneg (by norm_num))
    have hs := square (q'.cost t) 0 (by norm_num)
    norm_num at hs
    linarith only [hs,he0,he1]
  apply attained_of_trial q r hK hw (T:=latitudes 0 0) (valid _ _ (by norm_num) (by norm_num))
  have hbound := mul_le_mul_of_nonneg_left (upper r K hK.le) hw.le
  unfold total
  linarith only [upper q p hp,hbound,h]

/-- In each diverging-scale regime the ground-state infimum eventually is an
actual minimum among distinct five-point configurations. -/
theorem eventually_attained (q r : Kernel) {p K : ℕ → ℝ} {w : ℝ} (hw : 0<w)
    (hp : ∀ᶠ n in atTop, 0≤p n) (hK : Tendsto K atTop atTop) :
    ∀ᶠ n in atTop, ∃ X : Config, onSphereDistinct X ∧
      total q r (p n) (K n) w X = minimumEnergy q r (p n) (K n) w := by
  have hs := (Real.tendsto_exp_atTop.comp hK).eventually_gt_atTop (10*(1+w)/w)
  filter_upwards [hp,hK.eventually_gt_atTop 0,hs] with n hn hkn hbn
  exact attained_of_large q r hn hkn hw (by simpa [mul_comm] using (div_lt_iff₀ hw).mp hbn)

#print axioms eventually_attained
#print axioms attained_of_trial
end
end FiveAttainment
