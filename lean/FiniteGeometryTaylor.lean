import FiniteGeometryTrig
import FiniteGeometryResiduals
import FiniteGeometryTaylorRounding

namespace FiniteGeometryTaylor
open FiniteCover FiniteGeometryTrig Real
noncomputable section

private abbrev coeffMatches (a : Nat×Iv) (b : Nat×ℝ) := a.1=b.1 ∧ a.2.Encloses b.2
private theorem decodeScale : decode scale=1 := by norm_num [decode,realScale,scale]
private theorem fourDecode (v : Int) : decode (4*v)=4*decode v := by unfold decode; push_cast; ring

set_option maxHeartbeats 1000000 in
private theorem encodedWith (trig : Int→Iv×Iv)
    (trigok : ∀ a : Int, |decode a|≤4 → (trig a).1.Encloses (sin (decode a)) ∧ (trig a).2.Encloses (cos (decode a))) (b : Box) (hb : b.size=4)
    (ha : ∀ j : Fin 3, |midpointReal b (j.val+1)|≤4) (i : Fin 7) :
    let T := (taylorDataWith trig b).1[i.val]!
    T.center.Encloses (correlator (midpointReal b) i.val) ∧
    List.Forall₂ coeffMatches T.grad (gradient (midpointReal b) i.val) ∧
    errorBound (midpointReal b) (fun j=>decode (widthInt b j)) i.val ≤ decode T.err := by
  obtain ⟨I,J,K,L,rfl⟩ : ∃ I J K L : Iv, b=#[I,J,K,L] :=
    ⟨_,_,_,_,box_eta b hb⟩
  let b : Box := #[I,J,K,L]
  let u := midpointInt b 0
  let t := midpointInt b 1
  let B := midpointInt b 2
  let C := midpointInt b 3
  let du := widthInt b 0
  let dt := widthInt b 1
  let db := widthInt b 2
  let dc := widthInt b 3
  let U := decode u
  let T := decode t
  let V := decode B
  let W := decode C
  let ui := exactI u
  let st := (trig t).1
  let ct := (trig t).2
  let sb := (trig B).1
  let cb := (trig B).2
  let sc := (trig C).1
  let cc := (trig C).2
  let h1 := ct.neg
  let h2 := (st.mul cb).add (ct.mul sb)
  let h3 := (ct.mul sc).sub (st.mul cc)
  let dh2 := (ct.mul cb).sub (st.mul sb)
  let dh3 := ((ct.mul cc).add (st.mul sc)).neg
  let bc := (cb.mul cc).sub (sb.mul sc)
  let bs := (sb.mul cc).add (cb.mul sc)
  have h0 : (exactI scale).Encloses 1 := by rw [←decodeScale]; exact enclose_exact _
  have hu : ui.Encloses U := enclose_exact _
  have h4 : (exactI (4*u)).Encloses (4*U) := by rw [←fourDecode]; exact enclose_exact _
  obtain ⟨st',ct'⟩ := trigok t (ha 0)
  obtain ⟨sb',cb'⟩ := trigok B (ha 1)
  obtain ⟨sc',cc'⟩ := trigok C (ha 2)
  change st.Encloses (sin T) at st'
  change ct.Encloses (cos T) at ct'
  change sb.Encloses (sin V) at sb'
  change cb.Encloses (cos V) at cb'
  change sc.Encloses (sin W) at sc'
  change cc.Encloses (cos W) at cc'
  have h1' : h1.Encloses (-cos T) := ct'.neg
  have h2' : h2.Encloses (sin (T+V)) := by rw [sin_add]; exact (st'.mul cb').add (ct'.mul sb')
  have h3' : h3.Encloses (sin (W-T)) := by
    rw [sin_sub,mul_comm (sin W),mul_comm (cos W)]; exact (ct'.mul sc').sub (st'.mul cc')
  have dh2' : dh2.Encloses (cos (T+V)) := by rw [cos_add]; exact (ct'.mul cb').sub (st'.mul sb')
  have dh3' : dh3.Encloses (-cos (W-T)) := by
    rw [cos_sub,mul_comm (cos W),mul_comm (sin W)]; exact ((ct'.mul cc').add (st'.mul sc')).neg
  have bc' : bc.Encloses (cos (V+W)) := by rw [cos_add]; exact (cb'.mul cc').sub (sb'.mul sc')
  have bs' : bs.Encloses (sin (V+W)) := by rw [sin_add]; exact (sb'.mul cc').add (cb'.mul sc')
  have da : (ui.mul dh3).Encloses (-(U*cos (W-T))) := by simpa only [mul_neg] using hu.mul dh3'
  have da' : (ui.mul dh3).neg.Encloses (U*cos (W-T)) := by simpa only [neg_neg] using da.neg
  let prodErr := fun w : Int => ceilDiv (u*w*w) (2*scale*scale)+up du w
  let squareErr := fun w : Int => ceilDiv (w*w) (2*scale)
  have mids : b.map (fun x => (x.lo+x.hi)/2) = #[u,t,B,C] := by rfl
  have widths : (b.zip #[u,t,B,C]).map (fun ⟨x,v⟩ => x.hi-v) = #[du,dt,db,dc] := by rfl
  let entries : Array TaylorTerm := #[
    ⟨((ui.mul ui).times 2).sub (exactI scale),[(0,exactI (4*u))],up (2*du) du,1⟩,
    ⟨ui.mul h1,[(0,h1),(1,ui.mul st)],prodErr dt,2⟩,
    ⟨ui.mul h2,[(0,h2),(1,ui.mul dh2),(2,ui.mul dh2)],prodErr (dt+db),2⟩,
    ⟨ui.mul h3,[(0,h3),(1,ui.mul dh3),(3,(ui.mul dh3).neg)],prodErr (dt+dc),2⟩,
    ⟨sb.neg,[(2,cb.neg)],squareErr db,1⟩,
    ⟨sc.neg,[(3,cc.neg)],squareErr dc,1⟩,
    ⟨bc.neg,[(2,bs),(3,bs)],squareErr (db+dc),1⟩]
  have packed : taylorDataWith trig b = (entries,#[du,dt,db,dc]) := by
    unfold taylorDataWith
    simp only [mids,widths]
    rfl
  change (taylorDataWith trig b).1[i.val]!.center.Encloses (correlator (midpointReal b) i.val) ∧
    List.Forall₂ coeffMatches (taylorDataWith trig b).1[i.val]!.grad (gradient (midpointReal b) i.val) ∧
    errorBound (midpointReal b) (fun j=>decode (widthInt b j)) i.val ≤ decode (taylorDataWith trig b).1[i.val]!.err
  rw [packed]
  fin_cases i
  · change (((ui.mul ui).times 2).sub (exactI scale)).Encloses (2*U^2-1) ∧ List.Forall₂ coeffMatches [(0,exactI (4*u))] [(0,4*U)] ∧ 2*(decode du)^2≤decode (up (2*du) du)
    refine ⟨by simpa only [sq,mul_comm (2:ℝ)] using ((hu.mul hu).timesNat 2).sub h0,?_,anchorError_safe du⟩
    exact .cons ⟨rfl,h4⟩ (.nil)
  · change (ui.mul h1).Encloses (-U*cos T) ∧ List.Forall₂ coeffMatches [(0,h1),(1,ui.mul st)] [(0,-cos T),(1,U*sin T)] ∧ prodError U (decode du) (decode dt)≤decode (prodErr dt)
    refine ⟨by simpa only [mul_neg,neg_mul] using hu.mul h1',?_,productError_safe u du dt⟩
    exact .cons ⟨rfl,h1'⟩ (.cons ⟨rfl,hu.mul st'⟩ (.nil))
  · change (ui.mul h2).Encloses (U*sin (T+V)) ∧ List.Forall₂ coeffMatches [(0,h2),(1,ui.mul dh2),(2,ui.mul dh2)] [(0,sin (T+V)),(1,U*cos (T+V)),(2,U*cos (T+V))] ∧ prodError U (decode du) (decode dt+decode db)≤decode (prodErr (dt+db))
    refine ⟨hu.mul h2',?_,by simpa only [U,prodError,prodErr,decode_add] using productError_safe u du (dt+db)⟩
    exact .cons ⟨rfl,h2'⟩ (.cons ⟨rfl,hu.mul dh2'⟩ (.cons ⟨rfl,hu.mul dh2'⟩ (.nil)))
  · change (ui.mul h3).Encloses (U*sin (W-T)) ∧ List.Forall₂ coeffMatches [(0,h3),(1,ui.mul dh3),(3,(ui.mul dh3).neg)] [(0,sin (W-T)),(1,-(U*cos (W-T))),(3,U*cos (W-T))] ∧ prodError U (decode du) (decode dt+decode dc)≤decode (prodErr (dt+dc))
    refine ⟨hu.mul h3',?_,by simpa only [U,prodError,prodErr,decode_add] using productError_safe u du (dt+dc)⟩
    exact .cons ⟨rfl,h3'⟩ (.cons ⟨rfl,da⟩ (.cons ⟨rfl,da'⟩ (.nil)))
  · change (sb.neg).Encloses (-sin V) ∧ List.Forall₂ coeffMatches [(2,cb.neg)] [(2,-cos V)] ∧ (decode db)^2/2≤decode (squareErr db)
    refine ⟨sb'.neg,?_,squareError_safe db⟩
    exact .cons ⟨rfl,cb'.neg⟩ (.nil)
  · change (sc.neg).Encloses (-sin W) ∧ List.Forall₂ coeffMatches [(3,cc.neg)] [(3,-cos W)] ∧ (decode dc)^2/2≤decode (squareErr dc)
    refine ⟨sc'.neg,?_,squareError_safe dc⟩
    exact .cons ⟨rfl,cc'.neg⟩ (.nil)
  · change (bc.neg).Encloses (-cos (V+W)) ∧ List.Forall₂ coeffMatches [(2,bs),(3,bs)] [(2,sin (V+W)),(3,sin (V+W))] ∧ (decode db+decode dc)^2/2≤decode (squareErr (db+dc))
    refine ⟨bc'.neg,?_,by simpa only [decode_add] using squareError_safe (db+dc)⟩
    exact .cons ⟨rfl,bs'⟩ (.cons ⟨rfl,bs'⟩ (.nil))

/-- The exact seven physical correlations, including the one-sided anchor
remainder, are checked against the array populated by the integer replay. -/
def taylorData_valid (b : Box) (x : Point) (hx : Contains b x)
    (hu : 0≤midpointReal b 0) (ha : ∀ j : Fin 3, |midpointReal b (j.val+1)|≤4) (i : Fin 7) :
    ValidTerm (taylorData b).1[i.val]! (decide (i.val=0)) (correlator (coordinate x) i.val)
      (correlator (midpointReal b) i.val) (offset b x) := by
  obtain ⟨cen,grad,err⟩ := encodedWith sincos (fun _ => sincos_valid) b hx.1 ha i
  have eq : (fun j=>midpointReal b j+offset b x j)=coordinate x := by
    funext j; unfold offset; ring
  have rem := residuals (midpointReal b) (offset b x) (fun j=>decode (widthInt b j)) hu (width_valid b x hx) i
  rw [eq] at rem
  refine ⟨gradient (midpointReal b) i.val,cen,grad,rem.trans err,?_⟩
  intro h
  have hi : i.val=0 := of_decide_eq_true h
  rw [hi]
  have h0 := anchor_lower (midpointReal b) (offset b x)
  rwa [eq] at h0

#print axioms taylorData_valid
end
end FiniteGeometryTaylor

