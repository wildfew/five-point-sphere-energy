import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SphereFive

noncomputable section

structure Vec where
  x : ℝ
  y : ℝ
  z : ℝ

def dot (u v : Vec) : ℝ := u.x*v.x + u.y*v.y + u.z*v.z

structure Config where
  a : Vec
  b : Vec
  c : Vec
  d : Vec
  e : Vec

def squaredNorms (c : Config) : List ℝ :=
  [dot c.a c.a, dot c.b c.b, dot c.c c.c, dot c.d c.d, dot c.e c.e]

def pairProducts (c : Config) : List ℝ :=
  [dot c.a c.b, dot c.a c.c, dot c.a c.d, dot c.a c.e, dot c.b c.c,
   dot c.b c.d, dot c.b c.e, dot c.c c.d, dot c.c c.e, dot c.d c.e]

def energy (f : ℝ → ℝ) (c : Config) : ℝ := ((pairProducts c).map f).sum

def onSphereDistinct (c : Config) : Prop :=
  squaredNorms c = [1,1,1,1,1] ∧ ∀ t ∈ pairProducts c, t < 1

def latitudes (x y : ℝ) : Config :=
  ⟨⟨0,0,1⟩, ⟨Real.sqrt (1-x^2),0,x⟩, ⟨-Real.sqrt (1-x^2),0,x⟩,
   ⟨0,Real.sqrt (1-y^2),y⟩, ⟨0,-Real.sqrt (1-y^2),y⟩⟩

theorem norms (x y : ℝ) (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) :
    squaredNorms (latitudes x y) = [1,1,1,1,1] := by
  have hX := Real.sq_sqrt (sub_nonneg.mpr hx)
  have hY := Real.sq_sqrt (sub_nonneg.mpr hy)
  simp [squaredNorms, latitudes, dot, ← sq, hX, hY]

theorem products (x y : ℝ) (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) :
    pairProducts (latitudes x y) =
      [x,x,y,y,2*x^2-1,x*y,x*y,x*y,x*y,2*y^2-1] := by
  have hX := Real.sq_sqrt (sub_nonneg.mpr hx)
  have hY := Real.sq_sqrt (sub_nonneg.mpr hy)
  simp [pairProducts, latitudes, dot, ← sq, hX, hY]
  constructor <;> ring

theorem valid (x y : ℝ) (hx : x^2 < 1) (hy : y^2 < 1) :
    onSphereDistinct (latitudes x y) := by
  refine ⟨norms _ _ hx.le hy.le, ?_⟩
  rw [products _ _ hx.le hy.le]
  have hx1 : x < 1 := by nlinarith [sq_nonneg (x-1)]
  have hy1 : y < 1 := by nlinarith [sq_nonneg (y-1)]
  have hxy : x*y < 1 := by nlinarith [sq_nonneg (x-y)]
  have hxx : 2*x^2-1 < 1 := by linarith
  have hyy : 2*y^2-1 < 1 := by linarith
  simp [hx1,hy1,hxy,hxx,hyy]

theorem energy_formula (f : ℝ → ℝ) (x y : ℝ) (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) :
    energy f (latitudes x y) =
       2*f x + 2*f y + f (2*x^2-1) + f (2*y^2-1) + 4*f (x*y) := by
  simp [energy, products _ _ hx hy]
  ring

theorem bipyramid (f : ℝ → ℝ) :
    energy f (latitudes 0 (-(1/2))) = 6*f 0 + 3*f (-(1/2)) + f (-1) := by
  rw [energy_formula f 0 (-(1/2)) (by norm_num) (by norm_num)]
  norm_num
  ring

theorem square (f : ℝ → ℝ) (z : ℝ) (hz : z^2 ≤ 1) :
    energy f (latitudes z z) = 4*f z + 4*f (z^2) + 2*f (2*z^2-1) := by
  rw [energy_formula f z z hz hz, ← sq]
  ring

end
end SphereFive
