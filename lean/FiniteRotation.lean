import FiniteCongruence

namespace FiniteCore
open SphereFive FiveScale FiveFiniteLocal FivePointLimitGeometry Real
noncomputable section

/-- The three columns of an orientation-preserving orthogonal transformation. -/
structure Rotation where
  ex : Vec
  ey : Vec
  ez : Vec
  xx : dot ex ex=1
  yy : dot ey ey=1
  zz : dot ez ez=1
  xy : dot ex ey=0
  xz : dot ex ez=0
  yz : dot ey ez=0
  oriented : dot (FivePointLimitGeometry.cross ex ey) ez=1

def applyFrame (e f n v : Vec) : Vec :=
  ⟨v.x*e.x+v.y*f.x+v.z*n.x,v.x*e.y+v.y*f.y+v.z*n.y,v.x*e.z+v.y*f.z+v.z*n.z⟩

def Rotation.act (R : Rotation) (v : Vec) := applyFrame R.ex R.ey R.ez v

private theorem det_gram (e f n : Vec) :
    dot (FivePointLimitGeometry.cross e f) n ^2 = dot e e*dot f f*dot n n + 2*dot e f*dot e n*dot f n -
      dot e e*(dot f n)^2-dot f f*(dot e n)^2-dot n n*(dot e f)^2 := by
  unfold dot FivePointLimitGeometry.cross
  ring

private def scaledDiff (a : ℝ) (u v : Vec) : Vec := ⟨(u.x-v.x)/a,(u.y-v.y)/a,(u.z-v.z)/a⟩
private def negate (u : Vec) : Vec := ⟨-u.x,-u.y,-u.z⟩
private theorem coordDot (e f n u p : Vec) :
    dot (applyFrame e f n u) p = u.x*dot e p+u.y*dot f p+u.z*dot n p := by
  unfold dot applyFrame
  ring
private theorem commDot (u v : Vec) : dot u v=dot v u := by simp [dot,mul_comm]
private theorem diffDot (a : ℝ) (u v p : Vec) :
    dot (scaledDiff a u v) p=(dot u p-dot v p)/a := by unfold dot scaledDiff;ring
private theorem dotDiff (a : ℝ) (u v p : Vec) :
    dot p (scaledDiff a u v)=(dot p u-dot p v)/a := by rw [commDot,diffDot,commDot u p,commDot v p]
private theorem sameVec {u v : Vec} (hh : dot u u+dot v v=2*dot u v) : u=v := by
  unfold dot at hh
  have sum : (u.x-v.x)^2+(u.y-v.y)^2+(u.z-v.z)^2=0 := by linarith only [hh]
  have ex : u.x=v.x := by nlinarith only [sum,sq_nonneg (u.y-v.y),sq_nonneg (u.z-v.z),sq_nonneg (u.x-v.x)]
  have ey : u.y=v.y := by nlinarith only [sum,sq_nonneg (u.x-v.x),sq_nonneg (u.z-v.z),sq_nonneg (u.y-v.y)]
  have ez : u.z=v.z := by nlinarith only [sum,sq_nonneg (u.x-v.x),sq_nonneg (u.y-v.y),sq_nonneg (u.z-v.z)]
  cases u;cases v;simp_all

def RotationCongruent (X Y : Config) := ∃ R : Rotation, ∃ σ : Equiv.Perm (Fin 5),
    ∀ i, R.act (point Y i)=point X (σ i)

/-- For this representative a Gram orbit is a single proper rotation orbit:
reflecting the first column just exchanges the opposite shallow vertices. -/
theorem rotation_of_gram {X : Config} (hg : GramCongruent X rootConfig) : RotationCongruent X rootConfig := by
  obtain ⟨σ,gram⟩ := hg
  let A i := point X (σ i)
  let V := point rootConfig
  let r := sqrt (1-(-rootX)^2)
  let s := sqrt (1-(-rootY)^2)
  obtain ⟨lx,ux⟩ := root_in_core.1
  obtain ⟨ly,uy⟩ := root_in_core.2
  have hr : 0<r := Real.sqrt_pos.mpr (by nlinarith only [mul_pos (show 0<1-rootX by linarith only [ux]) (show 0<1+rootX by linarith only [lx])])
  have hs : 0<s := Real.sqrt_pos.mpr (by nlinarith only [mul_pos (show 0<1-rootY by linarith only [uy]) (show 0<1+rootY by linarith only [ly])])
  let e := scaledDiff (2*r) (A 1) (A 2)
  let f := scaledDiff (2*s) (A 3) (A 4)
  let n := A 0
  have gd (i j) : dot (A i) (A j)=dot (V i) (V j) := gram i j
  have ex (i) : dot e (A i)=(V i).x := by
    dsimp only [e];rw [diffDot,gd,gd]
    change ((r*(V i).x+0*(V i).y+-rootX*(V i).z)-(-r*(V i).x+0*(V i).y+-rootX*(V i).z))/(2*r)=_
    field_simp;ring
  have ey (i) : dot f (A i)=(V i).y := by
    dsimp only [f];rw [diffDot,gd,gd]
    change ((0*(V i).x+s*(V i).y+-rootY*(V i).z)-(0*(V i).x+-s*(V i).y+-rootY*(V i).z))/(2*s)=_
    field_simp;ring
  have ez (i) : dot n (A i)=(V i).z := by
    change dot (A 0) (A i)=_;rw [gd]; change 0*(V i).x+0*(V i).y+1*(V i).z=_;ring
  have xx : dot e e=1 := by change dot e (scaledDiff _ _ _)=_; rw [dotDiff,ex,ex];change (r-(-r))/(2*r)=1;field_simp;ring
  have yy : dot f f=1 := by change dot f (scaledDiff _ _ _)=_; rw [dotDiff,ey,ey];change (s-(-s))/(2*s)=1;field_simp;ring
  have zz : dot n n=1 := ez 0
  have xy : dot e f=0 := by change dot e (scaledDiff _ _ _)=_;rw [dotDiff,ex,ex];change ((0:ℝ)-0)/_=0;simp
  have xz : dot e n=0 := ex 0
  have yz : dot f n=0 := ey 0
  have ori := det_gram e f n
  rw [xx,yy,zz,xy,xz,yz] at ori
  norm_num at ori
  have acts (i) : applyFrame e f n (V i)=A i := by
    let U := applyFrame e f n (V i)
    have ue : dot U e=(V i).x := by simp [U,coordDot,xx,commDot f e,xy,commDot n e,xz]
    have uf : dot U f=(V i).y := by simp [U,coordDot,yy,xy,commDot n f,yz]
    have un : dot U n=(V i).z := by simp [U,coordDot,zz,xz,yz]
    apply sameVec
    change dot (applyFrame e f n (V i)) U+dot (A i) (A i)=2*dot (applyFrame e f n (V i)) (A i)
    rw [coordDot,coordDot,commDot e U,commDot f U,commDot n U,ue,uf,un,ex,ey,ez,gd]
    unfold dot;ring
  rcases ori with rot|mirror
  · exact ⟨⟨e,f,n,xx,yy,zz,xy,xz,yz,by linarith⟩,σ,acts⟩
  · have negDot (p : Vec) : dot (negate e) p = -dot e p := by unfold negate dot;ring
    have nn : dot (negate e) (negate e)=1 := by rw [negDot,commDot e (negate e),negDot,xx];ring
    have pr : dot (FivePointLimitGeometry.cross (negate e) f) n=1 := by
      have eqn : dot (FivePointLimitGeometry.cross (negate e) f) n= -dot (FivePointLimitGeometry.cross e f) n := by unfold dot FivePointLimitGeometry.cross negate;ring
      linarith
    let R : Rotation := ⟨negate e,f,n,nn,yy,zz,by rw [negDot,xy,neg_zero],by rw [negDot,xz,neg_zero],yz,pr⟩
    refine ⟨R,(Equiv.swap 1 2).trans σ,?_⟩
    intro i
    have changeSide : R.act (V i)=applyFrame e f n (V (Equiv.swap 1 2 i)) := by
      fin_cases i <;> simp [R,Rotation.act,V,point,rootConfig,latitudes,Equiv.swap_apply_def,applyFrame,negate]
    exact changeSide.trans (acts _)

theorem Rotation.preserves_dot (R : Rotation) (p q : Vec) :
    dot (R.act p) (R.act q)=dot p q := by
  have hx : dot R.ex (R.act q)=q.x := by
    rw [commDot,Rotation.act,coordDot,commDot R.ey R.ex,commDot R.ez R.ex,R.xx,R.xy,R.xz];ring
  have hy : dot R.ey (R.act q)=q.y := by
    rw [commDot,Rotation.act,coordDot,commDot R.ez R.ey,R.xy,R.yy,R.yz];ring
  have hz : dot R.ez (R.act q)=q.z := by
    rw [commDot,Rotation.act,coordDot,R.xz,R.yz,R.zz];ring
  change dot (applyFrame _ _ _ p) (R.act q)=_
  rw [coordDot,hx,hy,hz]
  rfl

theorem energy_of_rotation {X Y : Config} (hx : onSphereDistinct X) (hy : onSphereDistinct Y)
    (cong : RotationCongruent X Y) : FivePhysical.total FivePhysical.V X=FivePhysical.total FivePhysical.V Y := by
  obtain ⟨R,σ,h⟩ := cong
  have gd (i j : Fin 5) : dot (point (relabel X σ) i) (point (relabel X σ) j)=dot (point Y i) (point Y j) := by
    rw [point_relabel,point_relabel,←h,←h,R.preserves_dot]
  have gr : pairProducts (relabel X σ)=pairProducts Y := by
    simp only [pairProducts,List.cons.injEq,and_true]
    exact ⟨gd 0 1,gd 0 2,gd 0 3,gd 0 4,gd 1 2,gd 1 3,gd 1 4,gd 2 3,gd 2 4,gd 3 4⟩
  rw [FivePhysical.total_agrees hx.1,FivePhysical.total_agrees hy.1,
    ←relabel_energy X σ FiveRiesz.mixture]
  simp [energy,gr]

#print axioms energy_of_rotation
#print axioms rotation_of_gram
end
end FiniteCore
