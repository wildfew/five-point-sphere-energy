import GeometryLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace FiniteGeometryFrame
open SphereFive FivePointLimitGeometry Real
noncomputable section

def sc (r : ℝ) (v : Vec) : Vec := ⟨r*v.x,r*v.y,r*v.z⟩
private theorem scal (r : ℝ) (v w : Vec) : dot (sc r v) w = r*dot v w := by
  unfold sc dot; ring
private theorem flip (v w : Vec) : dot v w=dot w v := by simp [dot,mul_comm]
private theorem scar (r : ℝ) (v w : Vec) : dot v (sc r w) = r*dot v w := by
  rw [flip v,scal,flip w v]

private theorem normScale (v : Vec) {a : ℝ} (ha : 0<a) (hn : dot v v=a^2) :
    dot (sc a⁻¹ v) (sc a⁻¹ v) = 1 := by
  rw [scal,scar,hn]; field_simp

private theorem perp (n : Vec) : ∃ e : Vec, dot e e=1 ∧ dot e n=0 := by
  let p : Vec := ⟨-n.y,n.x,0⟩
  by_cases h : 0<n.x^2+n.y^2
  · let t := sqrt (n.x^2+n.y^2)
    have ht : 0<t := Real.sqrt_pos.mpr h
    have hsq : t^2=n.x^2+n.y^2 := Real.sq_sqrt h.le
    have hnn : dot p p=t^2 := by dsimp only [p,dot]; linarith only [hsq]
    refine ⟨sc t⁻¹ p,normScale _ ht hnn,?_⟩
    rw [scal]; dsimp only [dot,p]; ring
  · have hz : n.x=0 := by nlinarith [sq_nonneg n.x,sq_nonneg n.y]
    exact ⟨⟨1,0,0⟩,by norm_num [dot],by simp [dot,hz]⟩

structure Frame where
  axial : Vec
  normal : Vec
  unitA : dot axial axial=1
  unitN : dot normal normal=1
  orth : dot axial normal=0

def Frame.side (F : Frame) := cross F.axial F.normal

theorem Frame.parseval (F : Frame) (p q : Vec) :
    dot p q = dot p F.axial*dot q F.axial+dot p F.side*dot q F.side+
      dot p F.normal*dot q F.normal := by
  have hh := gram_cofactors F.axial F.normal p q
  simp only [determinant,F.unitA,F.unitN,F.orth,zero_pow (by decide : 2≠0),mul_one,sub_zero,
    one_mul,zero_mul] at hh
  dsimp only [Frame.side]
  linarith only [hh]

private theorem projections {A B : Vec} (hA : dot A A=1) (hB : dot B B=1) :
    let U := midpoint A B
    let D := halfDifference A B
    dot U U=(1+dot A B)/2 ∧ dot D D=(1-dot A B)/2 ∧ dot U D=0 := by
  dsimp only
  unfold midpoint halfDifference dot at *
  constructor
  · linarith only [hA,hB]
  constructor <;> linarith only [hA,hB]

private theorem midzero {U : Vec} (h : dot U U=0) (p : Vec) : dot p U=0 := by
  unfold dot at h ⊢
  have hx : U.x=0 := by nlinarith [sq_nonneg U.x,sq_nonneg U.y,sq_nonneg U.z]
  have hy : U.y=0 := by nlinarith [sq_nonneg U.x,sq_nonneg U.y,sq_nonneg U.z]
  have hz : U.z=0 := by nlinarith [sq_nonneg U.x,sq_nonneg U.y,sq_nonneg U.z]
  simp [hx,hy,hz]

/-- The chart frame exists also for a diametral longest pair, for which the
midpoint vanishes and its reference direction must be chosen independently. -/
theorem pole_frame {A B : Vec} (hA : dot A A=1) (hB : dot B B=1)
    (hAB : dot A B < -9/10) :
    ∃ (m s : ℝ) (F : Frame), 0≤m ∧ m<29/128 ∧ 97/100<s ∧ m^2+s^2=1 ∧
      (∀ p : Vec, dot p A = m*dot p F.axial + s*dot p F.normal) ∧
      (∀ p : Vec, dot p B = m*dot p F.axial - s*dot p F.normal) := by
  let U := midpoint A B
  let D := halfDifference A B
  let m := sqrt (dot U U)
  let s := sqrt (dot D D)
  obtain ⟨hu,hd,ho⟩ := projections hA hB
  change dot U U=_ at hu
  change dot D D=_ at hd
  change dot U D=0 at ho
  have nn (v : Vec) : 0≤dot v v := by unfold dot; nlinarith only [sq_nonneg v.x,sq_nonneg v.y,sq_nonneg v.z]
  have hm := Real.sqrt_nonneg (dot U U)
  have hm2 : m^2=dot U U := Real.sq_sqrt (nn _)
  have hs2 : s^2=dot D D := Real.sq_sqrt (nn _)
  have hs : 0<s := Real.sqrt_pos.mpr (by linarith only [hAB,hd])
  have hsmall : m<29/128 := by nlinarith only [hm2,hu,hAB,sq_nonneg (m-29/128)]
  have hlarge : 97/100<s := by nlinarith only [hs,hs2,hd,hAB]
  let n := sc s⁻¹ D
  have hn : dot n n=1 := normScale D hs hs2.symm
  have normD (p : Vec) : s*dot p n=dot p D := by
    dsimp only [n]; rw [scar,←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
  have ax : ∃ e : Vec, dot e e=1 ∧ dot e n=0 ∧ ∀ p : Vec,m*dot p e=dot p U := by
    by_cases h : m=0
    · obtain ⟨e,he,hp⟩ := perp n
      refine ⟨e,he,hp,?_⟩
      intro p
      rw [h,zero_mul,midzero (by simpa [h] using hm2.symm) p]
    · have hm' : 0<m := lt_of_le_of_ne (show 0≤m from hm) (Ne.symm h)
      refine ⟨sc m⁻¹ U,normScale U hm' hm2.symm,?_,?_⟩
      · dsimp only [n]; rw [scal,scar,ho,mul_zero,mul_zero]
      · intro p; rw [scar,←mul_assoc,mul_inv_cancel₀ h,one_mul]
  obtain ⟨e,he,hnn,heq⟩ := ax
  let F : Frame := ⟨e,n,he,hn,hnn⟩
  refine ⟨m,s,F,hm,hsmall,hlarge,by linarith only [hu,hd,hm2,hs2],?_,?_⟩
  · intro p
    change dot p A = m*dot p e+s*dot p n
    rw [heq,normD]; unfold U D midpoint halfDifference dot; ring
  · intro p
    change dot p B = m*dot p e-s*dot p n
    rw [heq,normD]; unfold U D midpoint halfDifference dot; ring

private theorem circle_angle {x y : ℝ} (h : x^2+y^2=1) :
    ∃ θ : ℝ, 0≤θ ∧ θ≤2*π ∧ cos θ=x ∧ sin θ=y := by
  have h₁ : -1≤x := by nlinarith [sq_nonneg y,sq_nonneg (x+1)]
  have h₂ : x≤1 := by nlinarith [sq_nonneg y,sq_nonneg (x-1)]
  have hh := Real.cos_arccos h₁ h₂
  have hs : sin (arccos x)=|y| := by
    rw [Real.sin_arccos,show 1-x^2=y^2 by linarith only [h],Real.sqrt_sq_eq_abs]
  by_cases hy : 0≤y
  · exact ⟨arccos x,Real.arccos_nonneg x,by linarith only [Real.arccos_le_pi x,Real.pi_pos],hh,by simpa [abs_of_nonneg hy] using hs⟩
  · exact ⟨2*π-arccos x,by linarith only [Real.arccos_le_pi x,Real.pi_pos],by linarith only [Real.arccos_nonneg x],by rw [Real.cos_two_pi_sub,hh],by rw [Real.sin_two_pi_sub,hs,abs_of_neg (lt_of_not_ge hy),neg_neg]⟩

/-- Every non-axial point in the three-row face has a true polar coordinate
angle.  The height and radius constants are those in the finite certificate. -/
theorem equatorial_chart {m s : ℝ} (F : Frame) (p : Vec)
    (hm : 0≤m) (hsmall : m<29/128) (hlarge : 97/100<s)
    (hp : dot p p=1)
    (hplus : m*dot p F.axial+s*dot p F.normal < 1/20)
    (hminus : m*dot p F.axial-s*dot p F.normal < 1/20) :
    let z := dot p F.normal
    let r := sqrt (1-z^2)
    ∃ θ : ℝ, 0≤θ ∧ θ≤2*π ∧ |z|<29/100 ∧ 957/1000<r ∧ r^2+z^2=1 ∧
      dot p F.axial=r*cos θ ∧ dot p F.side=r*sin θ := by
  dsimp only
  let a := dot p F.axial
  let b := dot p F.side
  let z := dot p F.normal
  let r := sqrt (1-z^2)
  have hs : 0<s := by linarith only [hlarge]
  have hh := F.parseval p p
  rw [hp] at hh
  change (1:ℝ)=a*a+b*b+z*z at hh
  have ha : -1≤a := by nlinarith only [hh,sq_nonneg b,sq_nonneg z,sq_nonneg (a+1)]
  have lower := mul_le_mul_of_nonneg_left ha hm
  change m*a+s*z < _ at hplus
  change m*a-s*z < _ at hminus
  have hab : |s*z|<1/20+m := abs_lt.mpr ⟨by linarith only [lower,hminus],by linarith only [lower,hplus]⟩
  rw [abs_mul,abs_of_pos hs] at hab
  have hheight : |z|<29/100 := by
    have hlin := mul_le_mul_of_nonneg_right hlarge.le (abs_nonneg z)
    linarith only [hlin,hab,hsmall]
  have hr : 0≤r := Real.sqrt_nonneg _
  have hsq := mul_self_lt_mul_self (abs_nonneg z) hheight
  rw [abs_mul_abs_self] at hsq
  have hact : 0≤1-z^2 := by nlinarith only [hsq]
  have hr2 : r^2=1-z^2 := Real.sq_sqrt hact
  have hr' : 957/1000<r := by nlinarith only [hr,hr2,hsq]
  have hrpos : 0<r := by linarith only [hr']
  have unit : (a/r)^2+(b/r)^2=1 := by
    field_simp
    nlinarith only [hr2,hh]
  obtain ⟨θ,hθ,hθu,hc,hsi⟩ := circle_angle unit
  refine ⟨θ,hθ,hθu,hheight,hr',by linarith only [hr2],?_,?_⟩
  · change a=r*cos θ
    rw [hc]; field_simp
  · change b=r*sin θ
    rw [hsi]; field_simp

#print axioms pole_frame
#print axioms equatorial_chart
end
end FiniteGeometryFrame

