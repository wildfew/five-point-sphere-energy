import TriangleLimit
import CompactFive
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open Filter Topology Real SphereFive FiveTriangle
open scoped BigOperators
namespace FiveTriangleFrame
noncomputable section

def diff (a b : Vec) : Vec := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def scale (s : ℝ) (a : Vec) : Vec := ⟨s*a.x,s*a.y,s*a.z⟩
private def cross (u v : Vec) : Vec :=
  ⟨u.y*v.z-u.z*v.y,u.z*v.x-u.x*v.z,u.x*v.y-u.y*v.x⟩
private def determinant (u v : Vec) := dot u u*dot v v-(dot u v)^2
private theorem gram_cofactors (u v z w : Vec) :
    determinant u v*dot z w = dot z (cross u v)*dot w (cross u v) +
      dot v v*dot z u*dot w u-dot u v*dot z u*dot w v-
      dot u v*dot z v*dot w u+dot u u*dot z v*dot w v := by
  simp [determinant,dot,cross]; ring
def U (X : Config) := diff X.d X.c
def V (X : Config) := diff X.e X.c
def normal (X : Config) := cross (U X) (V X)
def gram (X : Config) := determinant (U X) (V X)
def alpha (X : Config) :=
  (dot (U X) (V X)*dot (V X) X.c - dot (V X) (V X)*dot (U X) X.c)/gram X
def beta (X : Config) :=
  (dot (U X) (V X)*dot (U X) X.c - dot (U X) (U X)*dot (V X) X.c)/gram X
def weights (X : Config) : Fin 3 → ℝ := ![1-alpha X-beta X,alpha X,beta X]
def height (F : ℝ) (X : Config) := F*dot X.c (normal X)/gram X
def oriented (F : ℝ) (X : Config) := scale F⁻¹ (normal X)

private theorem flip (a b : Vec) : dot a b = dot b a := by unfold dot; ring
private theorem dotDiff (a b c : Vec) : dot a (diff b c) = dot a b - dot a c := by
  unfold dot diff; ring
private theorem diffDot (a b c : Vec) : dot (diff a b) c = dot a c - dot b c := by
  unfold dot diff; ring
private theorem dotScale (s : ℝ) (a b : Vec) : dot a (scale s b) = s * dot a b := by
  unfold dot scale; ring

private theorem sumWeights (X : Config) : ∑ j, weights X j = 1 := by
  simp [Fin.sum_univ_three,weights]; ring

private theorem affineRow (X : Config) (v : Fin 3 → ℝ) (hv : ∑ j, v j = 1) (z : Vec) :
    ∑ j, v j*dot z (vertex X j) = dot z X.c+v 1*dot z (U X)+v 2*dot z (V X) := by
  simp [Fin.sum_univ_three] at hv
  simp [Fin.sum_univ_three,vertex,U,V,dotDiff]
  linear_combination dot z X.c * hv

/-- Explicit affine foot, valid whenever the face is nondegenerate. -/
theorem explicitFoot {X : Config} {F : ℝ} (hF : F ≠ 0) (hD : gram X ≠ 0) :
    Foot X (weights X) (oriented F X) (height F X) := by
  refine ⟨sumWeights X, fun z => ?_⟩
  rw [affineRow X (weights X) (sumWeights X) z]
  change dot z X.c+alpha X*dot z (U X)+beta X*dot z (V X) = _
  have ha : gram X * alpha X =
      dot (U X) (V X)*dot (V X) X.c-dot (V X) (V X)*dot (U X) X.c := by
    unfold alpha; field_simp
  have hb : gram X * beta X =
      dot (U X) (V X)*dot (U X) X.c-dot (U X) (U X)*dot (V X) X.c := by
    unfold beta; field_simp
  have hg := gram_cofactors (U X) (V X) z X.c
  rw [flip X.c (U X),flip X.c (V X)] at hg
  have hsum : gram X*(dot z X.c+alpha X*dot z (U X)+beta X*dot z (V X)) =
      dot z (normal X)*dot X.c (normal X) := by
    rw [show gram X*(dot z X.c+alpha X*dot z (U X)+beta X*dot z (V X)) =
      gram X*dot z X.c+(gram X*alpha X)*dot z (U X)+(gram X*beta X)*dot z (V X) by ring]
    rw [ha,hb]
    unfold gram normal
    linear_combination hg
  rw [oriented,dotScale,height]
  apply (mul_left_cancel₀ hD)
  rw [hsum]
  field_simp

private theorem centeredRows (X : Config) {u : Fin 3 → ℝ} (hs : ∑ j, u j = 1)
    (hc : ∀ i, (∑ j, u j*dot (vertex X i) (vertex X j)) = 0) :
    dot (U X) X.c+u 1*dot (U X) (U X)+u 2*dot (U X) (V X) = 0 ∧
    dot (V X) X.c+u 1*dot (V X) (U X)+u 2*dot (V X) (V X) = 0 := by
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
  rw [affineRow X u hs] at h0 h1 h2
  simp [vertex] at h0 h1 h2
  constructor
  · change dot (diff X.d X.c) X.c+u 1*dot (diff X.d X.c) (U X)+u 2*dot (diff X.d X.c) (V X)=0
    simp only [diffDot]; linear_combination h1-h0
  · change dot (diff X.e X.c) X.c+u 1*dot (diff X.e X.c) (U X)+u 2*dot (diff X.e X.c) (V X)=0
    simp only [diffDot]; linear_combination h2-h0

theorem centeredWeights {X : Config} {u : Fin 3 → ℝ} (hD : gram X ≠ 0)
    (hs : ∑ j, u j = 1) (hc : ∀ i, (∑ j, u j*dot (vertex X i) (vertex X j)) = 0) :
    weights X = u := by
  obtain ⟨hp,hq⟩ := centeredRows X hs hc
  rw [flip (V X) (U X)] at hq
  have hpu : dot (U X) X.c = -(u 1*dot (U X) (U X)+u 2*dot (U X) (V X)) := by linarith
  have hpv : dot (V X) X.c = -(u 1*dot (U X) (V X)+u 2*dot (V X) (V X)) := by linarith
  have ha : alpha X = u 1 := by
    unfold alpha; apply (div_eq_iff hD).mpr; rw [hpu,hpv]; unfold gram determinant; ring
  have hb : beta X = u 2 := by
    unfold beta; apply (div_eq_iff hD).mpr; rw [hpu,hpv]; unfold gram determinant; ring
  simp [Fin.sum_univ_three] at hs
  funext j; fin_cases j <;> simp [weights,ha,hb]
  linarith

/-- Ordinary coordinatewise convergence of vectors and of five-point configurations. -/
structure VecLimit (v : ℕ → Vec) (v₀ : Vec) : Prop where
  x : Tendsto (fun n => (v n).x) atTop (𝓝 v₀.x)
  y : Tendsto (fun n => (v n).y) atTop (𝓝 v₀.y)
  z : Tendsto (fun n => (v n).z) atTop (𝓝 v₀.z)
structure ConfigLimit (X : ℕ → Config) (W : Config) : Prop where
  a : VecLimit (fun n => (X n).a) W.a
  b : VecLimit (fun n => (X n).b) W.b
  c : VecLimit (fun n => (X n).c) W.c
  d : VecLimit (fun n => (X n).d) W.d
  e : VecLimit (fun n => (X n).e) W.e

private theorem VecLimit.dotLim {v w : ℕ → Vec} {a b : Vec} (hv : VecLimit v a) (hw : VecLimit w b) :
    Tendsto (fun n => dot (v n) (w n)) atTop (𝓝 (dot a b)) :=
  ((hv.x.mul hw.x).add (hv.y.mul hw.y)).add (hv.z.mul hw.z)
private theorem VecLimit.diffLim {v w : ℕ → Vec} {a b : Vec} (hv : VecLimit v a) (hw : VecLimit w b) :
    VecLimit (fun n => diff (v n) (w n)) (diff a b) :=
  ⟨hv.x.sub hw.x,hv.y.sub hw.y,hv.z.sub hw.z⟩
private theorem VecLimit.crossLim {v w : ℕ → Vec} {a b : Vec} (hv : VecLimit v a) (hw : VecLimit w b) :
    VecLimit (fun n => cross (v n) (w n)) (cross a b) :=
  ⟨(hv.y.mul hw.z).sub (hv.z.mul hw.y),(hv.z.mul hw.x).sub (hv.x.mul hw.z),
   (hv.x.mul hw.y).sub (hv.y.mul hw.x)⟩

private theorem orientedAtLimit {W : Config} (hD : gram W ≠ 0)
    (ha : dot W.a W.a = 1) (hh : dot W.a W.b = -1)
    (hu : dot W.a (U W) = 0) (hv : dot W.a (V W) = 0) :
    let F := dot W.a (normal W)
    F ≠ 0 ∧ dot W.a (oriented F W) = 1 ∧ dot W.b (oriented F W) = -1 := by
  dsimp only
  have hx : gram W = dot W.a (normal W)*dot W.a (normal W) := by
    simpa [gram,normal,ha,hu,hv] using gram_cofactors (U W) (V W) W.a W.a
  have hy : -(gram W) = dot W.a (normal W)*dot W.b (normal W) := by
    simpa [gram,normal,hh,hu,hv] using gram_cofactors (U W) (V W) W.a W.b
  have hF : dot W.a (normal W) ≠ 0 := by intro hz; exact hD (by simpa [hz] using hx)
  refine ⟨hF,?_,?_⟩
  · rw [oriented,dotScale,inv_mul_cancel₀ hF]
  · rw [oriented,dotScale]
    field_simp
    apply mul_left_cancel₀ hF
    nlinarith

/-- A non-antipodal first pair of distinct unit face vertices forces the three
affine sites to be noncollinear when positive barycentric weights center them. -/
theorem nondegenerate {W : Config} {u : Fin 3 → ℝ} (hs : ∑ j, u j = 1)
    (hc : ∀ i, (∑ j, u j*dot (vertex W i) (vertex W j))=0)
    (hcc : dot W.c W.c = 1) (hdd : dot W.d W.d = 1)
    (hlo : -1 < dot W.c W.d) (hhi : dot W.c W.d < 1) : gram W ≠ 0 := by
  let A := dot (U W) (U W)
  let B := dot (U W) (V W)
  let C := dot (V W) (V W)
  let P := dot (U W) W.c
  let Q := dot (V W) W.c
  have h₁ := (centeredRows W hs hc).1
  have h₂ := (centeredRows W hs hc).2
  rw [flip (V W) (U W)] at h₂
  change P+u 1*A+u 2*B=0 at h₁
  change Q+u 1*B+u 2*C=0 at h₂
  have h₀ := hc 0
  rw [affineRow W u hs] at h₀
  change dot W.c W.c+u 1*dot W.c (U W)+u 2*dot W.c (V W)=0 at h₀
  rw [hcc,flip W.c (U W),flip W.c (V W)] at h₀
  change 1+u 1*P+u 2*Q=0 at h₀
  have hEq : (u 2)^2*(A*C-B^2) = A-P^2 := by
    linear_combination (u 2*A)*h₂ - A*h₀ + (P-u 2*B)*h₁
  have hA : A = 2-2*dot W.c W.d := by
    dsimp [A,U]; rw [diffDot,dotDiff,dotDiff,hcc,hdd,flip W.d W.c]; ring
  have hP : P = dot W.c W.d-1 := by
    dsimp [P,U]; rw [diffDot,hcc,flip W.d W.c]
  intro hz
  change A*C-B^2 = 0 at hz
  rw [hz,hA,hP] at hEq
  nlinarith [mul_pos (sub_pos.mpr hhi) (sub_pos.mpr hlo)]

/-- The same coordinatewise convergence delivered by FiveScale.compact_gram,
expressed using the named points of a relabeled configuration. -/
theorem fromCoordinates {X : ℕ → Config} {W : Config}
    (h : ∀ i j, Tendsto (fun n => FiveScale.coordinates (X n) i j) atTop
      (𝓝 (FiveScale.coordinates W i j))) : ConfigLimit X W :=
  ⟨⟨h 0 0,h 0 1,h 0 2⟩,⟨h 1 0,h 1 1,h 1 2⟩,⟨h 2 0,h 2 1,h 2 2⟩,
    ⟨h 3 0,h 3 1,h 3 2⟩,⟨h 4 0,h 4 1,h 4 2⟩⟩

theorem continuousFrame {X : ℕ → Config} {W : Config} (H : ConfigLimit X W)
    {u : Fin 3 → ℝ} (hs : ∑ j, u j = 1)
    (hc : ∀ i, (∑ j, u j*dot (vertex W i) (vertex W j)) = 0)
    (hD : gram W ≠ 0) (ha : dot W.a W.a = 1) (hab : dot W.a W.b = -1)
    (orth : ∀ i, dot W.a (vertex W i) = 0) :
    ∃ v : ℕ → Fin 3 → ℝ, ∃ N : ℕ → Vec, ∃ h : ℕ → ℝ,
      (∀ j, Tendsto (fun n => v n j) atTop (𝓝 (u j))) ∧
      (∀ᶠ n in atTop, Foot (X n) (v n) (N n) (h n)) ∧
      Tendsto (fun n => normalComponent (X n) true (N n)) atTop (𝓝 1) ∧
      Tendsto (fun n => normalComponent (X n) false (N n)) atTop (𝓝 (-1)) := by
  let F := dot W.a (normal W)
  have hU : VecLimit (fun n => U (X n)) (U W) := H.d.diffLim H.c
  have hV : VecLimit (fun n => V (X n)) (V W) := H.e.diffLim H.c
  have hN : VecLimit (fun n => normal (X n)) (normal W) := hU.crossLim hV
  have hG : Tendsto (fun n => gram (X n)) atTop (𝓝 (gram W)) :=
    ((hU.dotLim hU).mul (hV.dotLim hV)).sub ((hU.dotLim hV).pow 2)
  have hA : Tendsto (fun n => alpha (X n)) atTop (𝓝 (alpha W)) :=
    (((hU.dotLim hV).mul (hV.dotLim H.c)).sub ((hV.dotLim hV).mul (hU.dotLim H.c))).div hG hD
  have hB : Tendsto (fun n => beta (X n)) atTop (𝓝 (beta W)) :=
    (((hU.dotLim hV).mul (hU.dotLim H.c)).sub ((hU.dotLim hU).mul (hV.dotLim H.c))).div hG hD
  have hz0 := orth 0; have hz1 := orth 1; have hz2 := orth 2
  simp [vertex] at hz0 hz1 hz2
  have hd : dot W.a (U W)=0 := by simp [U,dotDiff,hz0,hz1]
  have he : dot W.a (V W)=0 := by simp [V,dotDiff,hz0,hz2]
  obtain ⟨hF,hnp,hnm⟩ := orientedAtLimit hD ha hab hd he
  refine ⟨fun n=>weights (X n),fun n=>oriented F (X n),fun n=>height F (X n),?_,?_,?_,?_⟩
  · intro j
    rw [← centeredWeights hD hs hc]
    fin_cases j
    · exact ((tendsto_const_nhds (x:=(1:ℝ))).sub hA).sub hB
    · exact hA
    · exact hB
  · filter_upwards [hG.eventually_ne hD] with n hn
    exact explicitFoot hF hn
  · rw [← hnp]
    simpa [normalComponent,oriented,dotScale,F] using (H.a.dotLim hN).const_mul F⁻¹
  · rw [← hnm]
    simpa [normalComponent,oriented,dotScale,F] using (H.b.dotLim hN).const_mul F⁻¹

/-- The complete (2,3) branch. All geometric assumptions concern the limiting
Gram matrix. There are no hypotheses about moving feet, barycentric coordinates,
determinants or limiting normals. -/
theorem triangleBranch {X : ℕ → Config} {W : Config} {u : Fin 3 → ℝ} {p K : ℕ → ℝ} {C : ℝ}
    (hcoord : ∀ i j, Tendsto (fun n => FiveScale.coordinates (X n) i j) atTop (𝓝 (FiveScale.coordinates W i j)))
    (hu : ∀ j, 0 < u j) (hs : ∑ j,u j = 1)
    (hc : ∀ i, (∑ j, u j*dot (vertex W i) (vertex W j)) = 0)
    (hy : ∀ j, dot (vertex W j) (vertex W j) = 1)
    (hd : ∀ i j, i ≠ j → -1 < dot (vertex W i) (vertex W j))
    (hcold : dot W.c W.d < 1) (ha : dot W.a W.a = 1) (hab : dot W.a W.b = -1)
    (orth : ∀ i, dot W.a (vertex W i) = 0)
    (hcap : ∀ᶠ n in atTop, ∀ s j, K n*correlation (X n) s j ≤ C)
    (hC : 0 ≤ C) (hK : Tendsto K atTop atTop) (hp : ∀ᶠ n in atTop, 0 ≤ p n)
    (hscale : Tendsto (fun n => p n/K n) atTop (𝓝 0)) (q r : FiveScale.Kernel) :
    (∀ s j, Tendsto (fun n => q.cost (p n) (correlation (X n) s j)) atTop (𝓝 1)) ∧
      4 < liminf (fun n => crossEnergy r (K n) (X n)) atTop := by
  have hD := nondegenerate hs hc (hy 0) (hy 1) (hd 0 1 (by decide)) hcold
  obtain ⟨v,N,h,hw,hf,hpos,hneg⟩ := continuousFrame (fromCoordinates hcoord) hs hc hD ha hab orth
  exact triangleFromCenteredLimit hu hs hy hd hc hw hf hcap hpos hneg hC hK hp hscale q r

private theorem unitAntipode {a b : Vec} (ha : dot a a = 1) (hb : dot b b = 1)
    (hab : dot a b ≤ -1) (c : Vec) : dot c a + dot c b = 0 := by
  unfold dot at *
  have H : (a.x+b.x)^2+(a.y+b.y)^2+(a.z+b.z)^2 ≤ 0 := by nlinarith
  have hx : a.x+b.x=0 := by nlinarith [sq_nonneg (a.y+b.y),sq_nonneg (a.z+b.z)]
  have hy : a.y+b.y=0 := by nlinarith [sq_nonneg (a.x+b.x),sq_nonneg (a.z+b.z)]
  have hz : a.z+b.z=0 := by nlinarith [sq_nonneg (a.x+b.x),sq_nonneg (a.y+b.y)]
  linear_combination c.x*hx+c.y*hy+c.z*hz

/-- A positive centered triangle in a nonpositive Gram matrix has no
antipodal pair. An antipodal pair would isolate the third vertex. -/
theorem triangleInnerLower {Y : Fin 3 → Vec} {u : Fin 3 → ℝ}
    (hu : ∀ j, 0 < u j) (hy : ∀ j, dot (Y j) (Y j) = 1)
    (hc : ∀ i, (∑ j, u j*dot (Y i) (Y j)) = 0)
    (hn : ∀ i j, i ≠ j → dot (Y i) (Y j) ≤ 0) {i j : Fin 3} (hij : i ≠ j) :
    -1 < dot (Y i) (Y j) := by
  by_contra! h
  have hfin : ∀ (a b : Fin 3), a ≠ b →
      ∃ k : Fin 3, k ≠ a ∧ k ≠ b ∧ ∀ d : Fin 3, d=k ∨ d=a ∨ d=b := by decide
  obtain ⟨k,hki,hkj,hall⟩ := hfin i j hij
  have he := unitAntipode (hy i) (hy j) h (Y k)
  have hi : dot (Y k) (Y i) = 0 := by linarith [hn k i hki,hn k j hkj]
  have hj : dot (Y k) (Y j) = 0 := by linarith [hn k i hki,hn k j hkj]
  have hsum : (∑ l, u l * dot (Y k) (Y l)) = u k * dot (Y k) (Y k) := by
    apply Finset.sum_eq_single k
    · intro l _ hl
      rcases hall l with hk|hl'|hl'
      · exact (hl hk).elim
      · simp [hl',hi]
      · simp [hl',hj]
    · simp
  rw [hc,hy,mul_one] at hsum
  linarith [hu k]

private theorem mixedMem (X : Config) (s : Bool) (j : Fin 3) :
    correlation X s j ∈ pairProducts X := by
  cases s <;> fin_cases j <;> simp [correlation,vertex,pairProducts]

private theorem sixLe (X : Config) (q : FiveScale.Kernel) (t : ℝ) :
    crossEnergy q t X ≤ energy (q.cost t) X := by
  simp [crossEnergy,Fin.sum_univ_three,correlation,vertex,energy,pairProducts,FiveScale.Kernel.cost]
  linarith only [(exp_pos (t*q.logProfile (dot X.a X.b))).le,
   (exp_pos (t*q.logProfile (dot X.c X.d))).le,(exp_pos (t*q.logProfile (dot X.c X.e))).le,
   (exp_pos (t*q.logProfile (dot X.d X.e))).le]

private theorem hardEventually {X : ℕ → Config} {t : ℕ → ℝ} (q : FiveScale.Kernel) {z : ℝ}
    (h : z < liminf (fun n => crossEnergy q (t n) (X n)) atTop) :
    ∀ᶠ n in atTop, z < crossEnergy q (t n) (X n) := by
  refine eventually_lt_of_lt_liminf h ?_
  refine ⟨0,?_⟩
  change ∀ᶠ n : ℕ in atTop, 0 ≤ crossEnergy q (t n) (X n)
  refine Eventually.of_forall (fun n => ?_)
  unfold crossEnergy
  exact Finset.sum_nonneg (fun j _ => add_nonneg (exp_pos _).le (exp_pos _).le)

/-- Combined true ten-pair energy, directly from the two conclusions of
triangleBranch. This form gives the strict obstruction on an eventual tail. -/
theorem combinedGap {X : ℕ → Config} {p K : ℕ → ℝ} (q r : FiveScale.Kernel) {w : ℝ}
    (hw : 0 < w)
    (slow : ∀ s j, Tendsto (fun n => q.cost (p n) (correlation (X n) s j)) atTop (𝓝 1))
    (hard : 4 < liminf (fun n => crossEnergy r (K n) (X n)) atTop) :
    ∃ d > (0:ℝ), ∀ᶠ n in atTop, 6+4*w+d < FiveScale.total q r (p n) (K n) w (X n) := by
  let H := liminf (fun n => crossEnergy r (K n) (X n)) atTop
  let z := (4+H)/2
  have hz : 4 < z := by dsimp [z,H]; linarith
  have hz' : z < H := by dsimp [z,H]; linarith
  have he := hardEventually r hz'
  have hsum : Tendsto (fun n => crossEnergy q (p n) (X n)) atTop (𝓝 6) := by
    have h (j : Fin 3) := (slow true j).add (slow false j)
    simpa only [crossEnergy,Fin.sum_univ_three,
      show (1:ℝ)+1+(1+1)+(1+1)=6 by norm_num] using ((h 0).add (h 1)).add (h 2)
  let d := w*(z-4)/2
  have hpos : 0 < d := by dsimp [d]; exact div_pos (mul_pos hw (sub_pos.mpr hz)) (by norm_num)
  have hslow := hsum.eventually_const_lt (show 6-d<6 by linarith)
  refine ⟨d,hpos,?_⟩
  filter_upwards [he,hslow] with n ha hb
  have hbound := add_le_add (sixLe (X n) q (p n)) (mul_le_mul_of_nonneg_left (sixLe (X n) r (K n)) hw.le)
  have hhard := mul_lt_mul_of_pos_left ha hw
  unfold FiveScale.total
  dsimp [d] at hb ⊢
  linarith only [hhard,hb,hbound]

/-- Full bounded-energy (2,3) exclusion from the compactness and Gram
classification data, without a correlation cutoff or a no-antipode assumption. -/
theorem triangleCritical {X : ℕ → Config} {W : Config} {u : Fin 3 → ℝ} {p K : ℕ → ℝ} {B w : ℝ}
    (hcoord : ∀ i j, Tendsto (fun n => FiveScale.coordinates (X n) i j) atTop (𝓝 (FiveScale.coordinates W i j)))
    (hu : ∀ j, 0 < u j) (hs : ∑ j,u j = 1)
    (hc : ∀ i, (∑ j, u j*dot (vertex W i) (vertex W j)) = 0)
    (hy : ∀ j, dot (vertex W j) (vertex W j) = 1)
    (hn : ∀ i j, i ≠ j → dot (vertex W i) (vertex W j) ≤ 0)
    (ha : dot W.a W.a = 1) (hab : dot W.a W.b = -1) (orth : ∀ i, dot W.a (vertex W i) = 0)
    (hK : Tendsto K atTop atTop) (hp : ∀ᶠ n in atTop, 0 ≤ p n)
    (hscale : Tendsto (fun n => p n/K n) atTop (𝓝 0)) (q r : FiveScale.Kernel)
    (hw : 0 < w) (hvalid : ∀ᶠ n in atTop, onSphereDistinct (X n))
    (henergy : ∀ᶠ n in atTop, FiveScale.total q r (p n) (K n) w (X n) ≤ B) :
    ∃ d > (0:ℝ), ∀ᶠ n in atTop, 6+4*w+d < FiveScale.total q r (p n) (K n) w (X n) := by
  let C := max 0 (Real.log (B/w))
  have hC : 0 ≤ C := le_max_left _ _
  have cap : ∀ᶠ n in atTop, ∀ s j, K n*correlation (X n) s j ≤ C := by
    filter_upwards [hK.eventually_gt_atTop 0,hvalid,henergy] with n hk hv he
    intro s j
    have hh := FiveScale.correlation_bound q r hk hw hv he (mixedMem (X n) s j)
    have hr := (le_div_iff₀ hk).mp hh
    exact (by simpa [mul_comm] using hr : K n * correlation (X n) s j ≤ Real.log (B/w)).trans (le_max_right _ _)
  have hlow := fun i j h => triangleInnerLower hu hy hc hn (i:=i) (j:=j) h
  have hi : dot W.c W.d < 1 := lt_of_le_of_lt (hn 0 1 (by decide)) zero_lt_one
  obtain ⟨slow,hard⟩ := triangleBranch hcoord hu hs hc hy hlow hi ha hab orth cap hC hK hp hscale q r
  exact combinedGap q r hw slow hard

/-- At comparable or subcritical scales one applies the single-hard-scale
estimate twice. This also includes p=K and does not require p/K→0. -/
theorem triangleSubcritical {X : ℕ → Config} {W : Config} {u : Fin 3 → ℝ}
    {p K : ℕ → ℝ} {B w : ℝ}
    (hcoord : ∀ i j, Tendsto (fun n => FiveScale.coordinates (X n) i j) atTop (𝓝 (FiveScale.coordinates W i j)))
    (hu : ∀ j, 0 < u j) (hs : ∑ j,u j = 1)
    (hc : ∀ i, (∑ j, u j*dot (vertex W i) (vertex W j)) = 0)
    (hy : ∀ j, dot (vertex W j) (vertex W j) = 1)
    (hn : ∀ i j, i ≠ j → dot (vertex W i) (vertex W j) ≤ 0)
    (ha : dot W.a W.a = 1) (hab : dot W.a W.b = -1) (orth : ∀ i, dot W.a (vertex W i) = 0)
    (hK : Tendsto K atTop atTop) (hp : Tendsto p atTop atTop) (hpK : ∀ᶠ n in atTop, p n ≤ K n)
    (q r : FiveScale.Kernel) (hw : 0 < w) (hvalid : ∀ᶠ n in atTop, onSphereDistinct (X n))
    (henergy : ∀ᶠ n in atTop, FiveScale.total q r (p n) (K n) w (X n) ≤ B) :
    ∃ d > (0:ℝ), ∀ᶠ n in atTop, 4+4*w+d < FiveScale.total q r (p n) (K n) w (X n) := by
  let C := max 0 (Real.log (B/w))
  have hC : 0 ≤ C := le_max_left _ _
  have capK : ∀ᶠ n in atTop, ∀ s j, K n*correlation (X n) s j ≤ C := by
    filter_upwards [hK.eventually_gt_atTop 0,hvalid,henergy] with n hk hv he
    intro s j
    have hh := FiveScale.correlation_bound q r hk hw hv he (mixedMem (X n) s j)
    have hr := (le_div_iff₀ hk).mp hh
    exact (by simpa [mul_comm] using hr : K n * correlation (X n) s j ≤ Real.log (B/w)).trans (le_max_right _ _)
  have capP : ∀ᶠ n in atTop, ∀ s j, p n*correlation (X n) s j ≤ C := by
    filter_upwards [capK,hpK,hp.eventually_gt_atTop 0] with n hg hpk hpp
    intro s j
    by_cases hx : 0 ≤ correlation (X n) s j
    · exact (mul_le_mul_of_nonneg_right hpk hx).trans (hg s j)
    · exact (mul_nonpos_of_nonneg_of_nonpos hpp.le (le_of_not_ge hx)).trans hC
  have hlow := fun i j h => triangleInnerLower hu hy hc hn (i:=i) (j:=j) h
  have hi : dot W.c W.d < 1 := lt_of_le_of_lt (hn 0 1 (by decide)) zero_lt_one
  have strictHard (t : ℕ → ℝ) (Q : FiveScale.Kernel) (ht : Tendsto t atTop atTop)
      (cap : ∀ᶠ n in atTop, ∀ s j, t n*correlation (X n) s j ≤ C) :
      4 < liminf (fun n => crossEnergy Q (t n) (X n)) atTop := by
    have hz : Tendsto (fun n => (0:ℝ)/t n) atTop (𝓝 0) := by
      simpa only [zero_div] using (tendsto_const_nhds (f:=atTop (α:=ℕ)) (x:=(0:ℝ)))
    exact (triangleBranch (p:=fun _=>0) hcoord hu hs hc hy hlow hi ha hab orth cap hC ht
      (Eventually.of_forall (fun _ => le_refl 0)) hz .gaussian Q).2
  have slow := strictHard p q hp capP
  have hard := strictHard K r hK capK
  let H := liminf (fun n => crossEnergy r (K n) (X n)) atTop
  let z := (4+H)/2
  have hz : 4 < z := by dsimp [z,H]; linarith
  have hz' : z < H := by dsimp [z,H]; linarith
  refine ⟨w*(z-4),mul_pos hw (sub_pos.mpr hz),?_⟩
  filter_upwards [hardEventually q slow,hardEventually r hz'] with n hq hr
  have hbound := add_le_add (sixLe (X n) q (p n)) (mul_le_mul_of_nonneg_left (sixLe (X n) r (K n)) hw.le)
  have hh := mul_lt_mul_of_pos_left hr hw
  unfold FiveScale.total
  linarith only [hq,hh,hbound]

#print axioms explicitFoot
#print axioms nondegenerate
#print axioms continuousFrame
#print axioms triangleBranch
#print axioms combinedGap
#print axioms triangleCritical
#print axioms triangleSubcritical
end
end FiveTriangleFrame
