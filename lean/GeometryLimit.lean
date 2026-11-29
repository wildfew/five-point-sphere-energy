import SphereFive

/-! Quantitative Gram estimates for a perturbation of two orthogonal antipodal pairs.
All vectors are in actual three-space. The denominator below is the determinant
of the Gram matrix of the two antipodal half differences. -/
namespace FivePointLimitGeometry

open SphereFive

noncomputable section

def midpoint (a b : Vec) : Vec :=
  ⟨(a.x+b.x)/2, (a.y+b.y)/2, (a.z+b.z)/2⟩

def halfDifference (a b : Vec) : Vec :=
  ⟨(a.x-b.x)/2, (a.y-b.y)/2, (a.z-b.z)/2⟩

def cross (u v : Vec) : Vec :=
  ⟨u.y*v.z-u.z*v.y, u.z*v.x-u.x*v.z, u.x*v.y-u.y*v.x⟩

def determinant (u v : Vec) : ℝ := dot u u * dot v v - (dot u v)^2

def transverseA (u v z : Vec) : ℝ := dot u u * dot v z - dot u v * dot u z
def transverseB (u v z : Vec) : ℝ := dot v v * dot u z - dot u v * dot v z

private theorem midpoint_orthogonal (a b : Vec) (h : dot a a = dot b b) :
    dot (midpoint a b) (halfDifference a b) = 0 := by
  simp [dot, midpoint, halfDifference] at *
  linarith

private theorem four_average (a b c d : Vec) :
    dot a c + dot a d + dot b c + dot b d =
      4*dot (midpoint a b) (midpoint c d) := by
  simp [dot, midpoint]
  ring

/-- The inverse of the three-vector Gram matrix expressed by a cross product. -/
theorem gram_cofactors (u v U V : Vec) :
    determinant u v * dot U V = dot U (cross u v) * dot V (cross u v) +
      dot v v*dot U u*dot V u - dot u v*dot U u*dot V v -
      dot u v*dot U v*dot V u + dot u u*dot U v*dot V v := by
  simp [determinant, dot, cross]
  ring

private theorem transpose_dot (a b : Vec) : dot a b = dot b a := by
  simp [dot]; ring

private theorem pair_average (a b z : Vec) :
    dot (midpoint a b) z = (dot a z+dot b z)/2 := by
  simp [dot, midpoint]; ring

private theorem constrained_cross (a b c d : Vec) :
    dot (midpoint a b) (halfDifference c d) = (dot a c-dot a d+dot b c-dot b d)/4 := by
  simp [dot,midpoint,halfDifference]; ring

/-- Four real observations bounded by ε control both signed marginal differences. -/
private theorem marginal_bounds {t₁ t₂ t₃ t₄ e : ℝ}
    (h₁ : t₁≤e) (h₂ : t₂≤e) (h₃ : t₃≤e) (h₄ : t₄≤e) :
    |(t₁-t₂+t₃-t₄)/4| ≤ e-(t₁+t₂+t₃+t₄)/4 ∧
    |(t₁+t₂-t₃-t₄)/4| ≤ e-(t₁+t₂+t₃+t₄)/4 := by
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

private theorem coordinate_upper {x z f s e δ D : ℝ}
    (hs : 1/2 ≤ s) (hs' : z ≤ 2)
    (h : x*s+f ≤ e*z) (hf : |f| ≤ δ*D) (he : 0≤e) (hδ : 0≤δ) (hD : 0≤D) :
    x ≤ 4*e+2*δ*D := by
  by_cases hx : x≤0
  · nlinarith [mul_nonneg hδ hD]
  · have hl := (mul_le_mul_of_nonneg_left hs (show 0 ≤ x by linarith))
    have hm := mul_le_mul_of_nonneg_right hs' he
    have hn := (abs_le.mp hf).1
    calc
      x = 2*(x*(1/2)) := by ring
      _ ≤ 2*(e*z-f) := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      _ ≤ _ := by linarith

private theorem product_lower {x y δ L : ℝ}
    (h₁ : -δ≤x) (h₂ : -δ≤y) (h₃ : x≤L) (h₄ : y≤L) (hδ : 0≤δ) (hL : 0≤L) :
    -δ*L ≤ x*y := by
  by_cases hx : 0≤x
  · by_cases hy : 0≤y
    · nlinarith [mul_nonneg hx hy, mul_nonneg hδ hL]
    · nlinarith [mul_le_mul_of_nonpos_right h₃ (by linarith : y ≤ 0), mul_nonneg hδ hL]
  · nlinarith [mul_le_mul_of_nonpos_left h₄ (show x ≤ 0 by linarith)]

/-- An intrinsic conditioning neighborhood of the limiting square. Here u and v
are half differences, n=u×v.  No coordinates or directions are prescribed. -/
structure NearSquare (U u V v z : Vec) (e δ : ℝ) : Prop where
  eps_nonneg : 0 ≤ e
  radius_nonneg : 0 ≤ δ
  radius_small : δ ≤ 1/16
  eps_small : e ≤ 1/32
  gram_lower : 1/2 ≤ determinant u v
  gram_upper : determinant u v ≤ 2
  pole_normal : 1/2 ≤ dot z (cross u v)
  pair_tilt : |dot u v| ≤ 1
  pole_tilt_a : |transverseA u v z| ≤ δ
  pole_tilt_b : |transverseB u v z| ≤ δ
  height_u : |dot U (cross u v)| ≤ δ
  height_v : |dot V (cross u v)| ≤ δ
  mean_small : |dot U V| ≤ 1/32

/-- In any square-limit sequence these hypotheses hold eventually with δ tending
to zero. The bound uses the actual four mixed Gram products and four pole products. -/
theorem square_patch_bounds (a b c d z : Vec) (e δ : ℝ)
    (hab : dot a a = dot b b) (hcd : dot c c = dot d d)
    (h₁ : dot a c ≤ e) (h₂ : dot a d ≤ e) (h₃ : dot b c ≤ e) (h₄ : dot b d ≤ e)
    (ha : dot a z ≤ e) (hb : dot b z ≤ e) (hc : dot c z ≤ e) (hd : dot d z ≤ e)
    (hnear : NearSquare (midpoint a b) (halfDifference a b)
      (midpoint c d) (halfDifference c d) z e δ) :
    let U := midpoint a b
    let V := midpoint c d
    let u := halfDifference a b
    let v := halfDifference c d
    let n := cross u v
    let S := determinant u v
    let D := e-dot U V
    0 ≤ D ∧ D ≤ 2*e ∧ |S*dot U V-dot U n*dot V n| ≤ 4*e^2 ∧
    |S*dot U z-dot U n*dot z n| ≤ δ*D ∧ |S*dot V z-dot V n*dot z n| ≤ δ*D ∧
    dot U n ≤ 5*e ∧ dot V n ≤ 5*e ∧
    -7*e ≤ dot a c ∧ -7*e ≤ dot a d ∧ -7*e ≤ dot b c ∧ -7*e ≤ dot b d := by
  dsimp only
  let U := midpoint a b
  let V := midpoint c d
  let u := halfDifference a b
  let v := halfDifference c d
  let n := cross u v
  let S := determinant u v
  let D := e-dot U V
  let x := dot U n
  let y := dot V n
  change NearSquare U u V v z e δ at hnear
  change 0 ≤ D ∧ D ≤ 2*e ∧ |S*dot U V-x*y| ≤ 4*e^2 ∧
    |S*dot U z-x*dot z n| ≤ δ*D ∧ |S*dot V z-y*dot z n| ≤ δ*D ∧
    x ≤ 5*e ∧ y ≤ 5*e ∧ -7*e ≤ dot a c ∧ -7*e ≤ dot a d ∧ -7*e ≤ dot b c ∧ -7*e ≤ dot b d
  have ht := four_average a b c d
  change _ = 4*dot U V at ht
  have hD : 0 ≤ D := by dsimp [D]; linarith
  have hDsmall : D ≤ 1/16 := by
    have hM := (abs_le.mp hnear.mean_small).1
    dsimp [D]; linarith [hnear.eps_small]
  obtain ⟨hAv,hBorig⟩ := marginal_bounds h₁ h₂ h₃ h₄
  rw [← constrained_cross a b c d] at hAv
  have ht' : (dot a c+dot a d+dot b c+dot b d)/4 =dot U V := by linarith [ht]
  rw [ht'] at hAv hBorig
  change |dot U v| ≤ D at hAv
  have hBu : |dot V u| ≤ D := by
    calc
      |dot V u| = |(dot a c+dot a d-dot b c-dot b d)/4| := by
        dsimp only [V,u]
        rw [constrained_cross c d a b,transpose_dot c a,transpose_dot c b,transpose_dot d a,transpose_dot d b]
        congr 1; ring
      _ ≤ D := hBorig
  have ortU := midpoint_orthogonal a b hab
  have ortV := midpoint_orthogonal c d hcd
  change dot U u = 0 at ortU
  change dot V v = 0 at ortV
  have hid := gram_cofactors u v U V
  rw [ortU,ortV] at hid
  simp only [mul_zero,zero_mul,add_zero,sub_zero] at hid
  have hid' : S*dot U V = x*y - dot u v*(dot U v*dot V u) := by
    dsimp only [S,x,y,n]
    linarith [hid]
  have hr := abs_mul (dot u v) (dot U v * dot V u)
  have hrho : |dot u v * (dot U v*dot V u)| ≤ D^2 := by
    rw [abs_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_right hnear.pair_tilt (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans (by simpa [pow_two] using mul_le_mul hAv hBu (abs_nonneg _) hD)
  have hErr : |S*dot U V-x*y| ≤ D^2 := by
    rw [show S*dot U V-x*y = -(dot u v * (dot U v*dot V u)) by linarith [hid'],
      abs_neg]
    exact hrho
  have hpU := gram_cofactors u v U z
  have hpV := gram_cofactors u v V z
  rw [ortU] at hpU
  rw [ortV] at hpV
  simp only [mul_zero,zero_mul,sub_zero,add_zero] at hpU hpV
  rw [transpose_dot z u,transpose_dot z v] at hpU hpV
  have hUz : dot U z ≤ e := by linarith [pair_average a b z]
  have hVz : dot V z ≤ e := by linarith [pair_average c d z]
  have hfU : |dot U v * transverseA u v z| ≤ δ*D := by
    rw [abs_mul]
    exact le_trans (mul_le_mul_of_nonneg_right hAv (abs_nonneg _))
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hnear.pole_tilt_a hD)
  have hfV : |dot V u * transverseB u v z| ≤ δ*D := by
    rw [abs_mul]
    exact le_trans (mul_le_mul_of_nonneg_right hBu (abs_nonneg _))
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hnear.pole_tilt_b hD)
  have hpU' : S*dot U z = x*dot z n + dot U v*transverseA u v z := by
    dsimp only [S,x,n,transverseA]; linarith only [hpU]
  have hpV' : S*dot V z = y*dot z n + dot V u*transverseB u v z := by
    dsimp only [S,y,n,transverseB]; linarith only [hpV]
  have hxu := coordinate_upper hnear.pole_normal hnear.gram_upper
    (show x*dot z n + dot U v*transverseA u v z ≤ e*S by
      rw [← hpU', mul_comm e S]; exact mul_le_mul_of_nonneg_left hUz (le_trans (by norm_num : (0:ℝ)≤1/2) hnear.gram_lower))
    hfU hnear.eps_nonneg hnear.radius_nonneg hD
  have hyv := coordinate_upper hnear.pole_normal hnear.gram_upper
    (show y*dot z n + dot V u*transverseB u v z ≤ e*S by
      rw [← hpV', mul_comm e S]; exact mul_le_mul_of_nonneg_left hVz (le_trans (by norm_num : (0:ℝ)≤1/2) hnear.gram_lower))
    hfV hnear.eps_nonneg hnear.radius_nonneg hD
  have hL : 0≤4*e+2*δ*D := by nlinarith only [mul_nonneg hnear.radius_nonneg hD,hnear.eps_nonneg]
  have hXY := product_lower (abs_le.mp hnear.height_u).1 (abs_le.mp hnear.height_v).1
    hxu hyv hnear.radius_nonneg hL
  have hnumer : -(δ*(4*e+2*δ*D))-D^2 ≤ S * dot U V := by
    linarith only [(abs_le.mp hErr).1,hXY]
  have hb0 : 0≤δ*(4*e+2*δ*D)+D^2 := by
    linarith only [mul_nonneg hnear.radius_nonneg hL, sq_nonneg D]
  have hlo : -2*(δ*(4*e+2*δ*D)+D^2) ≤ dot U V := by
    by_cases hm : 0≤dot U V
    · linarith only [hm,hb0]
    · have hh := mul_le_mul_of_nonpos_right hnear.gram_lower (le_of_not_ge hm)
      change S * dot U V ≤ (1/2)*dot U V at hh
      linarith only [hh,hnumer]
  have hAbsorb : D ≤ 2*e := by
    have hda := mul_le_mul hnear.radius_small hnear.radius_small hnear.radius_nonneg (by norm_num)
    have he1 := mul_le_mul_of_nonneg_right hda hD
    have he2 := mul_le_mul_of_nonneg_right hDsmall hD
    have he3 := mul_le_mul_of_nonneg_right hnear.radius_small hnear.eps_nonneg
    have hterm₁ : δ*δ*D ≤ (1/16:ℝ)*(1/16)*D := by linarith only [he1]
    have hterm₂ : D*D ≤ (1/16:ℝ)*D := by linarith only [he2]
    have hterm₃ : δ*e ≤ (1/16:ℝ)*e := he3
    have hrearr : D ≤ e + 8*δ*e + 4*(δ*δ*D) + 2*(D*D) := by
      dsimp only [D] at hlo ⊢
      linarith only [hlo]
    linarith only [hrearr,hterm₁,hterm₂,hterm₃,hnear.eps_nonneg]
  have hX' := hxu.trans (show 4*e+2*δ*D ≤ 5*e by
    linarith only [mul_le_mul hnear.radius_small hAbsorb hD (show (0:ℝ)≤1/16 by norm_num),hnear.eps_nonneg])
  have hY' := hyv.trans (show 4*e+2*δ*D ≤ 5*e by
    linarith only [mul_le_mul hnear.radius_small hAbsorb hD (show (0:ℝ)≤1/16 by norm_num),hnear.eps_nonneg])
  have hUzerr : |S*dot U z-x*dot z n| ≤ δ*D := by
    rw [show S*dot U z-x*dot z n = dot U v*transverseA u v z by linarith only [hpU']]
    exact hfU
  have hVzerr : |S*dot V z-y*dot z n| ≤ δ*D := by
    rw [show S*dot V z-y*dot z n = dot V u*transverseB u v z by linarith only [hpV']]
    exact hfV
  have hDsq := mul_le_mul hAbsorb hAbsorb hD (by linarith only [hnear.eps_nonneg])
  have hAll : |S*dot U V-x*y| ≤ 4*e^2 := by linarith only [hErr,hDsq]
  have hmm : -e ≤ dot U V := by dsimp only [D] at hAbsorb; linarith only [hAbsorb]
  exact ⟨hD,hAbsorb,hAll,hUzerr,hVzerr,hX',hY',by linarith only [ht,hmm,h₂,h₃,h₄],
    by linarith only [ht,hmm,h₁,h₃,h₄],by linarith only [ht,hmm,h₁,h₂,h₄],
    by linarith only [ht,hmm,h₁,h₂,h₃]⟩

#print axioms square_patch_bounds
end
end FivePointLimitGeometry

