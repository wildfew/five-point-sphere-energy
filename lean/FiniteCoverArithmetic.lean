import Std

namespace FiniteCover

abbrev scale : Int := 295147905179352825856

def ceilDiv (a b : Int) : Int := -((-a)/b)
def down (a b : Int) : Int := (a*b)/scale
def up (a b : Int) : Int := ceilDiv (a*b) scale

structure Iv where
  lo : Int
  hi : Int
deriving Repr, Inhabited, DecidableEq

def exactI (a : Int) : Iv := ⟨a,a⟩
def Iv.neg (a : Iv) : Iv := ⟨-a.hi,-a.lo⟩
def Iv.add (a b : Iv) : Iv := ⟨a.lo+b.lo,a.hi+b.hi⟩
def Iv.sub (a b : Iv) : Iv := ⟨a.lo-b.hi,a.hi-b.lo⟩
def Iv.mul (a b : Iv) : Iv :=
  let ac := a.lo*b.lo
  let ad := a.lo*b.hi
  let bc := a.hi*b.lo
  let bd := a.hi*b.hi
  ⟨min (min ac ad) (min bc bd)/scale,ceilDiv (max (max ac ad) (max bc bd)) scale⟩
def Iv.times (a : Iv) (n : Int) : Iv :=
  if 0≤n then ⟨a.lo*n,a.hi*n⟩ else ⟨a.hi*n,a.lo*n⟩
def Iv.divNat (a : Iv) (n : Nat) : Iv := ⟨a.lo/(n:Int),ceilDiv a.hi (n:Int)⟩
def Iv.mag (a : Iv) : Int := max (-a.lo) a.hi

def sincos (x : Int) : Iv × Iv := Id.run do
  let arg := exactI x
  let step := (arg.mul arg).neg
  let mut s := arg
  let mut c := exactI scale
  let mut ts := arg
  let mut tc := exactI scale
  for j in List.range 19 do
    let k := j+1
    ts := (ts.mul step).divNat ((2*k)*(2*k+1))
    tc := (tc.mul step).divNat ((2*k)*(2*k-1))
    s := s.add ts
    c := c.add tc
  return (⟨s.lo-1,s.hi+1⟩,⟨c.lo-1,c.hi+1⟩)

structure Jet where
  val : Iv
  slope : Iv
  curvature : Iv
deriving Inhabited, Repr

def potential (g : Int) : Jet :=
  let v : Iv := ⟨scale*scale/(scale-g),ceilDiv (scale*scale) (scale-g)⟩
  let v2 := v.mul v
  let v4 := v2.mul v2
  let v8 := v4.mul v4
  let v16 := v8.mul v8
  let v32 := v16.mul v16
  let s := v8.mul v2
  let h := (v32.mul v32).divNat 3
  ⟨s.add h,((s.times 10).add (h.times 64)).mul v,
    ((s.times 110).add (h.times 4160)).mul v2⟩

def minor (d e f : Int) (a b c : Iv) : Bool :=
  0<d && 0<e && 0<f && a.hi*a.hi<d*e &&
    d*c.hi*c.hi+e*b.hi*b.hi+f*a.hi*a.hi < d*e*f+2*a.lo*b.lo*c.lo

def heightHint (di ei fi : Int) (ai bi ci : Iv) : Int := Id.run do
  let mut right := scale+max 0 (max (ai.hi+bi.hi-di) (max (ai.hi+ci.hi-ei) (bi.hi+ci.hi-fi)))
  let mut left := 0
  for _ in List.range 10 do
    let mid := (left+right)/2
    if minor (di+mid) (ei+mid) (fi+mid) ai bi ci then right := mid else left := mid
  return right

def heightCorrection (d e f : Int) (ka kb kc : Iv) (x y z : Int) : Int :=
  let a := ka.divNat 2
  let b := kb.divNat 2
  let c := kc.divNat 2
  if minor d e f a b c then 0 else
  let di := d*x*x/(scale*scale)
  let ei := e*y*y/(scale*scale)
  let fi := f*z*z/(scale*scale)
  let ai := a.mul ((exactI x).mul (exactI y))
  let bi := b.mul ((exactI x).mul (exactI z))
  let ci := c.mul ((exactI y).mul (exactI z))
  let fallback := min 0 di + min 0 ei + min 0 fi - 2*(ai.hi+bi.hi+ci.hi)
  let right := heightHint di ei fi ai bi ci
  if 0≤right && minor (di+right) (ei+right) (fi+right) ai bi ci then max fallback (-3*right)
  else fallback

def ratDown (p q : Int) : Int := (p*scale)/q
def ratUp (p q : Int) : Int := ceilDiv (p*scale) q
def threshold : Int := ratUp 8037909621 1000000000
def cap : Int := ratUp 1 20
def qMin : Int := ratDown 957 1000
def zMax : Int := ratUp 29 100

end FiniteCover

