import FiniteCoverArithmetic

namespace FiniteCover

abbrev Box := Array Iv

def rootBox : Box := #[
  ⟨0,ratUp 29 128⟩,⟨0,ratUp 13 4⟩,⟨ratDown (-3) 16,ratUp 7 8⟩,⟨ratDown (-3) 16,ratUp 7 8⟩]

def coreBox : Box := #[
  ⟨ratUp 16735 1000000,ratDown 18737 1000000⟩,⟨ratUp (-5) 1000,ratDown 5 1000⟩,
  ⟨ratUp 1979297 10000000,ratDown 2079298 10000000⟩,
  ⟨ratUp 1979297 10000000,ratDown 2079298 10000000⟩]

def inside (a b : Box) : Bool := (List.range 4).all fun i =>
  let p := a[i]!; let q := b[i]!; q.lo≤p.lo && p.lo≤p.hi && p.hi≤q.hi

def split (a : Box) (axis : Nat) : Box × Box :=
  let p := a[axis]!
  let mid := (p.lo+p.hi)/2
  (a.set! axis ⟨p.lo,mid⟩,a.set! axis ⟨mid,p.hi⟩)

private def newton (n : Nat) : Nat → Nat → Nat
  | 0, g => g
  | fuel+1, g =>
    let k := (g+n/g)/2
    if k<g then newton n fuel k else g

/-- Checked lower square root; the postcondition is independent of Newton convergence. -/
def iSqrt (n : Int) (guess : Nat := 2^138) : Int :=
  let a : Int := newton n.toNat 170 guess
  if a*a≤n then a else 0

structure TaylorTerm where
  center : Iv
  grad : List (Nat × Iv)
  err : Int
  wt : Int
deriving Inhabited, Repr

def taylorDataWith (trig : Int → Iv × Iv) (b : Box) : Array TaylorTerm × Array Int := Id.run do
  let mids := b.map fun x => (x.lo+x.hi)/2
  let d := (b.zip mids).map fun ⟨x,v⟩ => x.hi-v
  let u := mids[0]!
  let (st,ct) := trig mids[1]!
  let (sb,cb) := trig mids[2]!
  let (sc,cc) := trig mids[3]!
  let h1 := ct.neg
  let h2 := (st.mul cb).add (ct.mul sb)
  let h3 := (ct.mul sc).sub (st.mul cc)
  let dh2 := (ct.mul cb).sub (st.mul sb)
  let dh3 := ((ct.mul cc).add (st.mul sc)).neg
  let bc := (cb.mul cc).sub (sb.mul sc)
  let bs := (sb.mul cc).add (cb.mul sc)
  let ui := exactI u
  let du := d[0]!
  let dt := d[1]!
  let db := d[2]!
  let dc := d[3]!
  let prodErr := fun w => ceilDiv (u*w*w) (2*scale*scale) + up du w
  let squareErr := fun w => ceilDiv (w*w) (2*scale)
  return (#[
    ⟨((ui.mul ui).times 2).sub (exactI scale),[(0,exactI (4*u))],up (2*du) du,1⟩,
    ⟨ui.mul h1,[(0,h1),(1,ui.mul st)],prodErr dt,2⟩,
    ⟨ui.mul h2,[(0,h2),(1,ui.mul dh2),(2,ui.mul dh2)],prodErr (dt+db),2⟩,
    ⟨ui.mul h3,[(0,h3),(1,ui.mul dh3),(3,(ui.mul dh3).neg)],prodErr (dt+dc),2⟩,
    ⟨sb.neg,[(2,cb.neg)],squareErr db,1⟩,
    ⟨sc.neg,[(3,cc.neg)],squareErr dc,1⟩,
    ⟨bc.neg,[(2,bs),(3,bs)],squareErr (db+dc),1⟩],d)

def domainIv (v : TaylorTerm) (d : Array Int) : Iv :=
  let e := v.grad.foldl (fun a jt => a+up jt.2.mag d[jt.1]!) v.err
  ⟨max (-scale) (v.center.lo-e),min scale (v.center.hi+e)⟩

def edgeIndices : Array (Nat × Nat) := #[(0,1),(0,2),(1,2)]

abbrev taylorData := taylorDataWith sincos

def reference (t : TaylorTerm) : Int :=
  min (ratDown 35 1000) (max (-scale) ((t.center.lo+t.center.hi)/2))

def slopeData (jetAt : Int → Jet) (t : TaylorTerm) := (jetAt (reference t)).slope

def heightDiag (jetAt : Int → Jet) (umax : Int) (intervals : Array Iv)
    (mt : Array Int) (slopes : Array Iv) (j : Nat) : Int :=
  let i := j+1
  let base := down (scale-up umax umax) (jetAt mt[j]!).curvature.lo -
    ceilDiv (2*slopes[i]!.hi*max 0 intervals[i]!.hi) (scale+qMin)
  let cost (k : Nat) := ceilDiv (slopes[k]!.hi*max 0 intervals[k]!.hi) (scale+qMin)
  if j=0 then base-cost 4-cost 5 else if j=1 then base-cost 4-cost 6 else base-cost 5-cost 6

def heightPart (jetAt : Int → Jet) (umax : Int) (intervals : Array Iv)
    (mt z : Array Int) (slopes : Array Iv) : Int :=
  let d := heightDiag jetAt umax intervals mt slopes
  heightCorrection (d 0) (d 1) (d 2) slopes[4]! slopes[5]! slopes[6]! z[0]! z[1]! z[2]!

def natSupport (jetAt : Int → Jet) (t : TaylorTerm) (v : Iv) : Int :=
  let a := reference t
  let p := jetAt a
  t.wt*(p.val.lo+(p.slope.mul (exactI (v.lo-a))).lo)

def affineSupport (jetAt : Int → Jet) (t : TaylorTerm) (anchor : Bool) : Int :=
  let a := reference t
  let p := jetAt a
  t.wt*(p.val.lo+(p.slope.mul (t.center.sub (exactI a))).lo-
    (if anchor then 0 else up p.slope.hi t.err))

def gradColumn (k : Iv) (w : Int) (col : Nat) : List (Nat × Iv) → Iv
  | [] => exactI 0
  | (j,g)::gs =>
    let rest := gradColumn k w col gs
    if j=col then ((k.mul g).times w).add rest else rest

def add7 (a : Nat → Int) := a 0+a 1+a 2+a 3+a 4+a 5+a 6
def iv7 (a : Nat → Iv) := ((((((a 0).add (a 1)).add (a 2)).add (a 3)).add (a 4)).add (a 5)).add (a 6)

def supportBase (jetAt : Int → Jet) (terms : Array TaylorTerm) (widths : Array Int)
    (ivs : Array Iv) : Int :=
  let natural := add7 (fun i => natSupport jetAt terms[i]! ivs[i]!)
  let affine := add7 (fun i => affineSupport jetAt terms[i]! (i==0))
  let column (j : Nat) := iv7 (fun i =>
    let t := terms[i]!
    gradColumn (slopeData jetAt t) t.wt j t.grad)
  let penalty (j : Nat) := up (column j).mag widths[j]!
  max (affine-penalty 0-penalty 1-penalty 2-penalty 3) natural

def poleMins (I : Array Iv) : Array Int :=
  let m (j : Nat) := min I[j]!.lo (down qMin I[j]!.lo)
  #[m 1,m 2,m 3]

def heightMaxima (mt : Array Int) (hf : Int) : Array Int :=
  let h (j : Nat) := min zMax (ceilDiv ((cap-mt[j]!)*scale) hf)
  #[h 0,h 1,h 2]

def faceCut (ivs : Array Iv) (z : Array Int) (far : Int) (idx : Nat) : Bool :=
  let (i,j) := edgeIndices[idx]!
  let zh := z[i]!
  let zk := z[j]!
  let qp := iSqrt ((scale*scale-zh*zh)*(scale*scale-zk*zk)) (2^136)/scale
  let v := ivs[4+idx]!
  max v.hi (up qp v.hi)+up zh zk<far || cap<min v.lo (down qp v.lo)-up zh zk

def exteriorWith (trig : Int → Iv × Iv) (jetAt : Int → Jet) (b : Box) : Bool :=
  let (terms,widths) := taylorDataWith trig b
  let intervals := terms.map fun v => domainIv v widths
  let umax := b[0]!.hi
  let hf := iSqrt (scale*scale-umax*umax) (2^68)
  if hf≤0 then false else
  let mt := poleMins intervals
  if cap<mt[0]! || cap<mt[1]! || cap<mt[2]! then true else
  let z := heightMaxima mt hf
  let far := 2*down b[0]!.lo b[0]!.lo-scale
  if faceCut intervals z far 0 || faceCut intervals z far 1 || faceCut intervals z far 2 then true else
  let base := supportBase jetAt terms widths intervals
  if base≤threshold then false else
  threshold<base+heightPart jetAt umax intervals mt z (terms.map (slopeData jetAt))

abbrev exterior := exteriorWith sincos potential

end FiniteCover

