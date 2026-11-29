import KernelLimit
import Mathlib.Order.LiminfLimsup

open Filter Topology Real SphereFive
open scoped BigOperators

namespace FiveTriangle
noncomputable section

def vertex (X : Config) (j : Fin 3) : Vec := ![X.c, X.d, X.e] j
def correlation (X : Config) (side : Bool) (j : Fin 3) : ℝ :=
  dot (if side then X.a else X.b) (vertex X j)
def normalComponent (X : Config) (side : Bool) (N : Vec) : ℝ :=
  dot (if side then X.a else X.b) N
def crossEnergy (q : FiveScale.Kernel) (t : ℝ) (X : Config) : ℝ :=
  ∑ j : Fin 3, (q.cost t (correlation X true j) + q.cost t (correlation X false j))

/-- Barycentric description of the foot hN of the origin on the triangular face.
Only the vector identity and the projections of the two poles are needed. -/
structure Foot (X : Config) (v : Fin 3 → ℝ) (N : Vec) (h : ℝ) : Prop where
  normalized : ∑ j, v j = 1
  barycentric : ∀ z : Vec, ∑ j, v j * dot z (vertex X j) = h * dot z N

private theorem weightedTangent (v t : Fin 3 → ℝ) (m : ℝ)
    (hv : ∀ j, 0 ≤ v j) (hs : ∑ j, v j = 1) :
    exp m * (1 + (∑ j, v j*t j) - m) ≤ ∑ j, v j*exp (t j) := by
  have point (j : Fin 3) : v j*(exp m * (1+t j-m)) ≤ v j*exp (t j) := by
    apply mul_le_mul_of_nonneg_left _ (hv j)
    have ha := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t j-m)) (exp_pos m).le
    rw [← Real.exp_add, add_sub_cancel] at ha
    linarith only [ha]
  calc
    _ = ∑ j, v j*(exp m*(1+t j-m)) := by
      simp only [show ∀ j, v j*(exp m*(1+t j-m)) =
          exp m*(v j + v j*t j - v j*m) from fun j => by ring]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, hs]
      ring
    _ ≤ _ := Finset.sum_le_sum (fun j _ => point j)

private theorem meanIdentity (X : Config) (v : Fin 3 → ℝ) (N : Vec) (h K : ℝ)
    (hf : Foot X v N h) (s : Bool) :
    ∑ j, v j*(K*correlation X s j) = (K*h)*normalComponent X s N := by
  calc
    _ = K* ∑ j, v j*dot (if s then X.a else X.b) (vertex X j) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl
      intro j _; unfold correlation; ring
    _ = _ := by rw [hf.barycentric]; unfold normalComponent; ring

private theorem kernelLower (q : FiveScale.Kernel) {K g : ℝ} (hK : 0 ≤ K) (hg : g < 1) :
    exp (K*g) ≤ q.cost K g := by
  cases q with
  | gaussian => exact le_rfl
  | riesz => exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (FiveScale.riesz_log_bounds hg).1 hK)

private theorem kernelUpper (q : FiveScale.Kernel) {K g C : ℝ} (hK : 0 ≤ K)
    (hg : g < 1/2) (hcap : K*g ≤ C) (hC : 0 ≤ C) : q.cost K g ≤ exp (2*C) := by
  cases q with
  | gaussian => exact Real.exp_le_exp.mpr (show K*g ≤ 2*C by linarith)
  | riesz =>
    apply Real.exp_le_exp.mpr
    have hr := mul_le_mul_of_nonneg_left (FiveScale.riesz_log_bounds (show g<1 by linarith)).2 hK
    change K*(-Real.log (1-g)) ≤ 2*C
    refine hr.trans ?_
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 1-g by linarith)).2
    nlinarith only [hcap,mul_nonneg hC (show 0 ≤ 1/2-g by linarith)]

/-- A quantitative Jensen estimate on the actual six cross products. -/
theorem weightedHard (X : Config) (v : Fin 3 → ℝ) (N : Vec) (h K L : ℝ)
    (q : FiveScale.Kernel) (hf : Foot X v N h) (hK : 0 ≤ K)
    (hv : ∀ j, 0 ≤ v j) (hL : 0 < L) (hvL : ∀ j, v j ≤ L)
    (hg : ∀ s j, correlation X s j < 1) :
    (2/L)*exp ((K*h)*((normalComponent X true N + normalComponent X false N)/2))
      ≤ crossEnergy q K X := by
  let m := (K*h)*((normalComponent X true N + normalComponent X false N)/2)
  let u (s : Bool) (j : Fin 3) := K*correlation X s j
  have t (s : Bool) := weightedTangent v (u s) m hv hf.normalized
  have ht := t true
  have hh := t false
  dsimp only [u] at ht hh
  rw [meanIdentity X v N h K hf] at ht hh
  have hj : 2*exp m ≤ (∑ j, v j*exp (u true j)) + ∑ j, v j*exp (u false j) := by
    calc
      _ = exp m*(1+(K*h)*normalComponent X true N-m) +
          exp m*(1+(K*h)*normalComponent X false N-m) := by dsimp [m]; ring
      _ ≤ _ := add_le_add ht hh
  have he (j : Fin 3) (s : Bool) : v j*exp (u s j) ≤ L * q.cost K (correlation X s j) :=
    mul_le_mul (hvL j) (kernelLower q hK (hg s j)) (exp_pos _).le hL.le
  have hc : 2*exp m ≤ L*crossEnergy q K X := by
    refine hj.trans ?_
    unfold crossEnergy
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_add]
    exact add_le_add (he j true) (he j false)
  have hdiv := (div_le_iff₀ hL).mpr (by linarith only [hc] : 2*exp m ≤ crossEnergy q K X * L)
  convert hdiv using 1; ring

private theorem signedHeight {H a b C : ℝ} (hC : 0 ≤ C) (hp : 1/2 ≤ a)
    (hm : b ≤ -1/2) (ha : H*a ≤ C) (hb : H*b ≤ C) : |H| ≤ 2*C := by
  apply abs_le.mpr
  by_cases h : 0 ≤ H
  · constructor <;> nlinarith [mul_le_mul_of_nonneg_left hp h]
  · constructor <;> nlinarith [mul_le_mul_of_nonpos_left hm (le_of_not_ge h)]

/-- A positive lower barycentric weight controls every negative correlation, even
though the energy bound gives only upper correlation bounds. -/
theorem scaledPatch (X : Config) (v : Fin 3 → ℝ) (N : Vec) (h K C δ : ℝ)
    (hf : Foot X v N h) (hC : 0 ≤ C) (hδ : 0 < δ) (hw : ∀ j, δ ≤ v j)
    (hg : ∀ s j, K*correlation X s j ≤ C)
    (hp : 1/2 ≤ normalComponent X true N) (hm : normalComponent X false N ≤ -1/2)
    (hn : ∀ s, |normalComponent X s N| ≤ 2) :
    |K*h| ≤ 2*C ∧ ∀ s j, |K*correlation X s j| ≤ C+5*C/δ := by
  have hws (s : Bool) : (K*h)*normalComponent X s N ≤ C := by
    rw [← meanIdentity X v N h K hf]
    calc
      _ ≤ ∑ j, v j*C := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hg s j) (hδ.le.trans (hw j)))
      _ = C := by rw [← Finset.sum_mul,hf.normalized,one_mul]
  have hh := signedHeight hC hp hm (hws true) (hws false)
  refine ⟨hh, fun s j => ?_⟩
  have hl : |(K*h)*normalComponent X s N| ≤ 4*C := by
    rw [abs_mul]; nlinarith only [mul_le_mul hh (hn s) (abs_nonneg _) (by linarith : 0 ≤ 2*C)]
  have nd (i : Fin 3) : 0 ≤ C-K*correlation X s i := sub_nonneg.mpr (hg s i)
  have hterm := Finset.single_le_sum (s := Finset.univ) (f := fun i => v i*(C-K*correlation X s i))
      (fun i _ => mul_nonneg (hδ.le.trans (hw i)) (nd i)) (Finset.mem_univ j)
  have hid : (∑ i, v i*(C-K*correlation X s i)) = C - (K*h)*normalComponent X s N := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hf.normalized,one_mul]
    rw [meanIdentity X v N h K hf]
  rw [hid] at hterm
  have hdiff := mul_le_mul_of_nonneg_right (hw j) (nd j)
  have hb : C-K*correlation X s j ≤ 5*C/δ := (le_div_iff₀ hδ).mpr (by
    nlinarith only [hdiff,hterm,(abs_le.mp hl).1])
  apply abs_le.mpr; constructor <;> linarith [div_nonneg (show 0 ≤ 5*C by linarith) hδ.le,hg s j]

/-- At a nondegenerate centered triangle of unit vectors the largest barycentric
coordinate is strictly below one half. -/
theorem strictWeight {v : Fin 3 → ℝ} {Y : Fin 3 → Vec}
    (hv : ∀ j, 0 < v j) (hs : ∑ j, v j = 1) (hu : ∀ j, dot (Y j) (Y j) = 1)
    (hd : ∀ i j, i ≠ j → -1 < dot (Y i) (Y j))
    (hc : ∀ i, (∑ j, v j*dot (Y i) (Y j)) = 0) (i : Fin 3) : v i < 1/2 := by
  obtain ⟨j,hji⟩ := exists_ne i
  let f (j : Fin 3) := v j*(1+dot (Y i) (Y j))
  have hf : f i < ∑ j, f j := by
    apply Finset.single_lt_sum (j:=j) hji (Finset.mem_univ i) (Finset.mem_univ j)
    · exact mul_pos (hv j) (by linarith [hd i j hji.symm])
    · intro k _ hk
      exact mul_nonneg (hv k).le (by linarith [hd i k hk.symm])
  have hsum : (∑ j, f j) = 1 := by
    simp only [f,mul_add,mul_one,Finset.sum_add_distrib,hs,hc,add_zero]
  rw [hsum] at hf
  dsimp [f] at hf
  rw [hu] at hf
  linarith

private theorem boundedProduct {a b : ℕ → ℝ} {B : ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, |b n| ≤ B) : Tendsto (fun n => a n*b n) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
     (show Tendsto (fun n => |a n| * B) atTop (𝓝 0) by
       simpa using ((tendsto_zero_iff_abs_tendsto_zero _).1 ha).mul_const B)
  · exact Eventually.of_forall (fun n => abs_nonneg _)
  · filter_upwards [hb] with n hn
    change |a n*b n| ≤ |a n| * B
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)

/-- Geometric assumptions on the triangle branch, stated in coordinates. The
positive barycentric margin and cap hold eventually by continuity at the limiting
nondegenerate face. The upper product bound is supplied by bounded hard energy. -/
structure Neighborhood (X : ℕ → Config) (v : ℕ → Fin 3 → ℝ) (N : ℕ → Vec)
    (h K : ℕ → ℝ) (C δ L : ℝ) : Prop where
  bary : ∀ᶠ n in atTop, Foot (X n) (v n) (N n) (h n)
  weights : ∀ᶠ n in atTop, ∀ j, δ ≤ v n j ∧ v n j ≤ L
  cap : ∀ᶠ n in atTop, ∀ s j, K n*correlation (X n) s j ≤ C
  polePos : Tendsto (fun n => normalComponent (X n) true (N n)) atTop (𝓝 1)
  poleNeg : Tendsto (fun n => normalComponent (X n) false (N n)) atTop (𝓝 (-1))

/-- Six slow mixed interactions converge individually to one. A strict real
liminf greater than four comes from the six hard interactions alone. Both
kernels can independently be Gaussian or normalized Riesz. -/
theorem triangleLimit {X : ℕ → Config} {v : ℕ → Fin 3 → ℝ} {N : ℕ → Vec}
    {p K h : ℕ → ℝ} {C δ L : ℝ} (H : Neighborhood X v N h K C δ L)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hL : 0 < L) (hhalf : L < 1/2)
    (hK : Tendsto K atTop atTop) (hp : ∀ᶠ n in atTop, 0 ≤ p n)
    (hscale : Tendsto (fun n => p n/K n) atTop (𝓝 0)) (q : FiveScale.Kernel)
    (r : FiveScale.Kernel := .gaussian) :
    (∀ s j, Tendsto (fun n => q.cost (p n) (correlation (X n) s j)) atTop (𝓝 1)) ∧
      4 < liminf (fun n => crossEnergy r (K n) (X n)) atTop := by
  have hpLo := H.polePos.eventually_const_lt (show (1/2:ℝ)<1 by norm_num)
  have hpHi := H.polePos.eventually_lt_const (show (1:ℝ)<2 by norm_num)
  have hmLo := H.poleNeg.eventually_const_lt (show (-2:ℝ)< -1 by norm_num)
  have hmHi := H.poleNeg.eventually_lt_const (show (-1:ℝ)< -1/2 by norm_num)
  have hpatch : ∀ᶠ n in atTop, |K n*h n| ≤ 2*C ∧
      ∀ s j, |K n*correlation (X n) s j| ≤ C+5*C/δ := by
    filter_upwards [H.bary,H.weights,H.cap,hpLo,hpHi,hmLo,hmHi] with n hf hv hg ha hb hc hd
    apply scaledPatch (X n) (v n) (N n) (h n) (K n) C δ hf hC hδ (fun j => (hv j).1)
      hg ha.le hd.le
    intro s
    cases s <;> apply abs_le.mpr <;> constructor <;> linarith
  have hKpos := hK.eventually_gt_atTop 0
  have hg0 (s j) : Tendsto (fun n => correlation (X n) s j) atTop (𝓝 0) := by
    have h₁ := boundedProduct (a:=fun n => (K n)⁻¹) (b:=fun n => K n*correlation (X n) s j)
      hK.inv_tendsto_atTop (hpatch.mono (fun n hn => hn.2 s j))
    apply h₁.congr'
    filter_upwards [hKpos] with n hn
    field_simp
  constructor
  · intro s j
    have h₁ := boundedProduct (b:=fun n => K n*correlation (X n) s j)
      hscale (hpatch.mono (fun n hn => hn.2 s j))
    have hprod : Tendsto (fun n => p n*correlation (X n) s j) atTop (𝓝 0) := by
      apply h₁.congr'
      filter_upwards [hKpos] with n hn
      field_simp
    simpa using q.finite hp (hg0 s j) hprod
  · have htilt : Tendsto (fun n => (normalComponent (X n) true (N n)+
        normalComponent (X n) false (N n))/2) atTop (𝓝 0) := by
      simpa using (H.polePos.add H.poleNeg).div_const 2
    have hsmall := boundedProduct (b:=fun n => K n*h n) htilt (hpatch.mono (fun n hn => hn.1))
    have hbar : Tendsto (fun n => (2/L)*exp ((K n*h n)*
          ((normalComponent (X n) true (N n)+normalComponent (X n) false (N n))/2)))
        atTop (𝓝 (2/L)) := by
      convert ((Real.continuous_exp.continuousAt.tendsto.comp hsmall).const_mul (2/L)) using 1
      · funext n; dsimp; congr 2; ring
      · simp
    have hv : (4:ℝ) < 2/L := (lt_div_iff₀ hL).mpr (by linarith)
    let z := (4+2/L)/2
    have hz : 4 < z := by dsimp [z]; linarith
    have he := hbar.eventually_const_lt (show z < 2/L by dsimp [z]; linarith)
    have sub : ∀ᶠ n in atTop, ∀ s j, correlation (X n) s j < 1/2 := by
      apply (eventually_all).2
      intro s; apply (eventually_all).2
      intro j; exact (hg0 s j).eventually_lt_const (by norm_num)
    have hlo : ∀ᶠ n in atTop, z ≤ crossEnergy r (K n) (X n) := by
      filter_upwards [H.bary,H.weights,hKpos,sub,he] with n hf hw hk hg hn
      exact hn.le.trans (weightedHard (X n) (v n) (N n) (h n) (K n) L r hf hk.le
        (fun j => (hδ.le.trans (hw j).1)) hL (fun j => (hw j).2)
        (fun s j => (hg s j).trans (by norm_num)))
    have hhi : ∀ᶠ n in atTop, crossEnergy r (K n) (X n) ≤ 6*exp (2*C) := by
      filter_upwards [H.cap,sub,hKpos] with n hi hs hk
      unfold crossEnergy
      calc
        _ ≤ ∑ _j : Fin 3, (exp (2*C)+exp (2*C)) := by
          apply Finset.sum_le_sum; intro j _
          exact add_le_add (kernelUpper r hk.le (hs true j) (hi true j) hC)
                           (kernelUpper r hk.le (hs false j) (hi false j) hC)
        _ = _ := by simp; ring
    exact hz.trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop hhi) hlo)

/-- Input version with no supplied barycentric margins. They are extracted from
the centered limiting triangle and convergence of the three foot coordinates. -/
theorem triangleFromCenteredLimit {X : ℕ → Config} {v : ℕ → Fin 3 → ℝ}
    {N : ℕ → Vec} {p K h : ℕ → ℝ} {C : ℝ} {u : Fin 3 → ℝ} {Y : Fin 3 → Vec}
    (hu : ∀ j, 0 < u j) (hs : ∑ j, u j = 1) (hy : ∀ j, dot (Y j) (Y j) = 1)
    (hd : ∀ i j, i ≠ j → -1 < dot (Y i) (Y j))
    (hc : ∀ i, (∑ j, u j*dot (Y i) (Y j)) = 0)
    (hw : ∀ j, Tendsto (fun n => v n j) atTop (𝓝 (u j)))
    (hf : ∀ᶠ n in atTop, Foot (X n) (v n) (N n) (h n))
    (hcap : ∀ᶠ n in atTop, ∀ s j, K n*correlation (X n) s j ≤ C)
    (hpos : Tendsto (fun n => normalComponent (X n) true (N n)) atTop (𝓝 1))
    (hneg : Tendsto (fun n => normalComponent (X n) false (N n)) atTop (𝓝 (-1)))
    (hC : 0 ≤ C) (hK : Tendsto K atTop atTop) (hp : ∀ᶠ n in atTop, 0 ≤ p n)
    (hscale : Tendsto (fun n => p n/K n) atTop (𝓝 0)) (q : FiveScale.Kernel)
    (r : FiveScale.Kernel := .gaussian) :
    (∀ s j, Tendsto (fun n => q.cost (p n) (correlation (X n) s j)) atTop (𝓝 1)) ∧
      4 < liminf (fun n => crossEnergy r (K n) (X n)) atTop := by
  let lower := Finset.univ.inf' Finset.univ_nonempty u
  let upper := Finset.univ.sup' Finset.univ_nonempty u
  have hl : 0 < lower := (Finset.lt_inf'_iff _).mpr (fun j _ => hu j)
  have hh : upper < 1/2 := (Finset.sup'_lt_iff _).mpr (fun j _ => strictWeight hu hs hy hd hc j)
  let δ := lower/2
  let L := (upper+1/2)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hμ : 0 < L := by
    have h₀ : u 0 ≤ upper := Finset.le_sup' _ (Finset.mem_univ 0)
    dsimp [L]; linarith [hu 0]
  have hhalf : L < 1/2 := by dsimp [L]; linarith
  have margins : ∀ᶠ n in atTop, ∀ j, δ ≤ v n j ∧ v n j ≤ L := by
    apply (eventually_all).2; intro j
    have h₁ : lower ≤ u j := Finset.inf'_le _ (Finset.mem_univ j)
    have h₂ : u j ≤ upper := Finset.le_sup' _ (Finset.mem_univ j)
    have h₃ : δ < u j := by dsimp [δ]; linarith
    have h₄ : u j < L := by dsimp [L]; linarith
    filter_upwards [(hw j).eventually_const_lt h₃,(hw j).eventually_lt_const h₄] with n ha hb
    exact ⟨ha.le,hb.le⟩
  exact triangleLimit ⟨hf,margins,hcap,hpos,hneg⟩ hC hδ hμ hhalf hK hp hscale q r

#print axioms strictWeight
#print axioms scaledPatch
#print axioms triangleLimit
#print axioms triangleFromCenteredLimit
end
end FiveTriangle
