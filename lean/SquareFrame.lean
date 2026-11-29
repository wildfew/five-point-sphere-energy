import GeometryLimit
import SquareScaling
import SquarePatchLower

open Filter Topology SphereFive FivePointLimitGeometry FiveScale
namespace FiveSquareFrame
noncomputable section

abbrev Array5 := Fin 5 → Fin 3 → ℝ
def vector (W : Array5) (i : Fin 5) : Vec := ⟨W i 0,W i 1,W i 2⟩
def config (W : Array5) : Config := ⟨vector W 0, vector W 1, vector W 2, vector W 3, vector W 4⟩
@[simp] theorem reconstruct (X : Config) : config (coordinates X) = X := by cases X; rfl

def U (X : Config) := midpoint X.a X.b
def V (X : Config) := midpoint X.c X.d
def u (X : Config) := halfDifference X.a X.b
def v (X : Config) := halfDifference X.c X.d
def normal (X : Config) := cross (u X) (v X)
def S (X : Config) := determinant (u X) (v X)
def z (X : Config) := dot X.e (normal X)
def x (X : Config) := dot (U X) (normal X)
def y (X : Config) := dot (V X) (normal X)
def m (X : Config) := dot (U X) (V X)
def pa (X : Config) := dot (U X) X.e
def pb (X : Config) := dot (V X) X.e
def tilt (X : Config) := dot (u X) (v X)
def ca (X : Config) := transverseA (u X) (v X) X.e
def cb (X : Config) := transverseB (u X) (v X) X.e

theorem crossMean_eq (X : Config) : FiveSquare.crossMean X = m X := by
  unfold FiveSquare.crossMean m U V midpoint dot
  ring
theorem poleA_eq (X : Config) : FiveSquare.poleA X = pa X := by
  unfold FiveSquare.poleA pa U midpoint dot
  ring
theorem poleB_eq (X : Config) : FiveSquare.poleB X = pb X := by
  unfold FiveSquare.poleB pb V midpoint dot
  ring

/-- Intrinsic square-limit invariants in the oriented labeling. -/
structure AtSquare (Q : Config) : Prop where
  gram : S Q=1
  pole : z Q=1
  heightA : x Q=0
  heightB : y Q=0
  mean : m Q=0
  tilt0 : tilt Q=0
  transverse1 : ca Q=0
  transverse2 : cb Q=0

private theorem continuous_frame {X : ℕ → Config} {W : Array5}
    (h : ∀ i j, Tendsto (fun n => coordinates (X n) i j) atTop (𝓝 (W i j)))
    (f : Config → ℝ) (hf : Continuous (fun A : Array5 => f (config A))) :
    Tendsto (fun n => f (X n)) atTop (𝓝 (f (config W))) := by
  have hA : Tendsto (fun n => coordinates (X n)) atTop (𝓝 W) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (h i))
  simpa [Function.comp_def] using (hf.tendsto W).comp hA

macro "frame_poly" : tactic =>
  `(tactic| (simp only [S,z,x,y,m,tilt,ca,cb,U,V,u,v,normal,determinant,transverseA,transverseB,
       midpoint,halfDifference,cross,config,vector,dot]; fun_prop))

theorem eventual_patch {X : ℕ → Config} {W : Array5} {K : ℕ → ℝ} {C : ℝ}
    (hC : 0≤C) (hK : Tendsto K atTop atTop)
    (h : ∀ i j, Tendsto (fun n => coordinates (X n) i j) atTop (𝓝 (W i j)))
    (hQ : AtSquare (config W)) :
    ∀ᶠ n in atTop, NearSquare (U (X n)) (u (X n)) (V (X n)) (v (X n)) (X n).e
      (C/K n) (1/16) := by
  have hs := continuous_frame h S (by frame_poly)
  have hz := continuous_frame h z (by frame_poly)
  have hx := continuous_frame h x (by frame_poly)
  have hy := continuous_frame h y (by frame_poly)
  have hm := continuous_frame h m (by frame_poly)
  have ht := continuous_frame h tilt (by frame_poly)
  have ha := continuous_frame h ca (by frame_poly)
  have hb := continuous_frame h cb (by frame_poly)
  rw [hQ.gram] at hs
  rw [hQ.pole] at hz
  rw [hQ.heightA] at hx
  rw [hQ.heightB] at hy
  rw [hQ.mean] at hm
  rw [hQ.tilt0] at ht
  rw [hQ.transverse1] at ha
  rw [hQ.transverse2] at hb
  have small {f : ℕ → ℝ} {d : ℝ} (hh : Tendsto f atTop (𝓝 0)) (hd : 0<d) :
      ∀ᶠ n in atTop, |f n|≤d := ((show Tendsto (fun n => |f n|) atTop (𝓝 0) by
        simpa using hh.abs).eventually_lt_const hd).mono (fun _ => le_of_lt)
  filter_upwards [hK.eventually_ge_atTop 0, (hK.const_div_atTop C).eventually_lt_const
    (by norm_num : (0:ℝ)<1/32), hs.eventually_const_lt (by norm_num : (1:ℝ)/2<1),
    hs.eventually_lt_const (by norm_num : (1:ℝ)<2),
    hz.eventually_const_lt (by norm_num : (1:ℝ)/2<1), small ht (by norm_num : (0:ℝ)<1),
    small ha (by norm_num : (0:ℝ)<1/16),small hb (by norm_num : (0:ℝ)<1/16),
    small hx (by norm_num : (0:ℝ)<1/16),small hy (by norm_num : (0:ℝ)<1/16),
    small hm (by norm_num : (0:ℝ)<1/32)] with n kn en slo shi zn tn an bn xn yn mn
  exact ⟨div_nonneg hC kn,by norm_num,le_rfl,en.le,slo.le,shi.le,zn.le,tn,an,bn,xn,yn,mn⟩

#print axioms eventual_patch

theorem square_bounds {X : ℕ → Config} {W : Array5} {K : ℕ → ℝ} {C : ℝ}
    (hC : 0≤C) (hK : Tendsto K atTop atTop)
    (h : ∀ i j, Tendsto (fun n => coordinates (X n) i j) atTop (𝓝 (W i j)))
    (hQ : AtSquare (config W)) (hv : ∀ n, onSphereDistinct (X n))
    (cap : ∀ᶠ n in atTop, ∀ g ∈ pairProducts (X n), g ≤ C/K n) :
    FiveSquarePatch.Patch X K (x ∘ X) (y ∘ X) (S ∘ X) (z ∘ X) C := by
  have hp := eventual_patch hC hK h hQ
  have data : ∀ᶠ n in atTop,
      |K n*m (X n)| ≤ C ∧ K n*x (X n) ≤ 5*C ∧ K n*y (X n) ≤ 5*C ∧
      |K n*(S (X n)*m (X n)-x (X n)*y (X n))| ≤ 4*C^2/K n ∧
      |K n*(S (X n)*pa (X n)-x (X n)*z (X n))| ≤ 2*C ∧
      |K n*(S (X n)*pb (X n)-y (X n)*z (X n))| ≤ 2*C := by
    filter_upwards [hp,cap,hK.eventually_gt_atTop 0] with n patch gcap kn
    let F := X n
    let e := C/K n
    have hvv := (hv n).1
    change squaredNorms F = _ at hvv
    simp [squaredNorms] at hvv
    have bound (g : ℝ) (hg : g ∈ pairProducts F) : g≤e := gcap g hg
    have H := square_patch_bounds F.a F.b F.c F.d F.e e (1/16) (by simp [hvv])
      (by simp [hvv]) (bound _ (by simp [pairProducts])) (bound _ (by simp [pairProducts]))
      (bound _ (by simp [pairProducts])) (bound _ (by simp [pairProducts]))
      (bound _ (by simp [pairProducts])) (bound _ (by simp [pairProducts]))
      (bound _ (by simp [pairProducts])) (bound _ (by simp [pairProducts])) patch
    obtain ⟨hlo,hhi,hm,hpa,hpb,hx,hy,_⟩ := H
    change 0≤e-m F at hlo
    change e-m F≤2*e at hhi
    have hab : |m F|≤e := abs_le.mpr ⟨by linarith,by linarith⟩
    have ke : K n*e = C := by dsimp [e]; field_simp [kn.ne']
    have scale {a l : ℝ} (ha : a≤l*e) : K n*a ≤ l*C := by
      nlinarith only [mul_le_mul_of_nonneg_left ha kn.le,congrArg (fun q : ℝ => l*q) ke]
    change x F≤5*e at hx
    change y F≤5*e at hy
    change |S F*m F-x F*y F| ≤ 4*e^2 at hm
    change |S F*pa F-x F*z F| ≤ (1/16)*(e-m F) at hpa
    change |S F*pb F-y F*z F| ≤ (1/16)*(e-m F) at hpb
    have he : 0≤e := div_nonneg hC kn.le
    simp only [abs_mul,abs_of_pos kn]
    refine ⟨?_,scale hx,scale hy,?_,scale (by linarith [hpa,hhi]),scale (by linarith [hpb,hhi])⟩
    · exact (mul_le_mul_of_nonneg_left hab kn.le).trans_eq ke
    · apply (mul_le_mul_of_nonneg_left hm kn.le).trans_eq
      dsimp [e]
      field_simp [kn.ne']
      <;> ring
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [FiveSquareScaling.Vanishes,Function.comp_def,hQ.heightA] using continuous_frame h x (by frame_poly)
  · simpa [FiveSquareScaling.Vanishes,Function.comp_def,hQ.heightB] using continuous_frame h y (by frame_poly)
  · simpa [Function.comp_def,hQ.gram] using continuous_frame h S (by frame_poly)
  · simpa [Function.comp_def,hQ.pole] using continuous_frame h z (by frame_poly)
  · simpa [crossMean_eq] using data.mono (fun _ hn => hn.1)
  · exact data.mono (fun _ hn => hn.2.1)
  · exact data.mono (fun _ hn => hn.2.2.1)
  · simpa [crossMean_eq] using data.mono (fun _ hn => hn.2.2.2.1)
  · simpa [poleA_eq] using data.mono (fun _ hn => hn.2.2.2.2.1)
  · simpa [poleB_eq] using data.mono (fun _ hn => hn.2.2.2.2.2)

#print axioms square_bounds
end
end FiveSquareFrame

