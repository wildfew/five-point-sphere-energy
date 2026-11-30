import FiniteCoverBounds
import FiniteGeometrySeries

namespace FiniteGeometryTrig
open FiniteCover Real
noncomputable section

private structure State where
  s : Iv
  c : Iv
  ts : Iv
  tc : Iv

private def next (d : Iv) (a : State) (k : ℕ) : State :=
  let ts := (a.ts.mul d).divNat ((2*k)*(2*k+1))
  let tc := (a.tc.mul d).divNat ((2*k)*(2*k-1))
  ⟨a.s.add ts,a.c.add tc,ts,tc⟩

private def states (x : Int) : ℕ → State
  | 0 => ⟨exactI x,exactI scale,exactI x,exactI scale⟩
  | k+1 => next (((exactI x).mul (exactI x)).neg) (states x k) (k+1)

private def pad (a : Iv) : Iv := ⟨a.lo-1,a.hi+1⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem implements (x : Int) :
    sincos x = (pad (states x 19).s,pad (states x 19).c) := by rfl

private theorem scale_eq : decode scale=1 := by norm_num [decode,realScale,scale]

private theorem state_valid (x : Int) (n : ℕ) :
    let y := decode x
    (states x n).ts.Encloses (term y 1 n) ∧ (states x n).tc.Encloses (term y 0 n) ∧
    (states x n).s.Encloses (∑ j∈Finset.range (n+1),term y 1 j) ∧
    (states x n).c.Encloses (∑ j∈Finset.range (n+1),term y 0 j) := by
  dsimp only
  let y := decode x
  have one : (exactI scale).Encloses 1 := by simpa only [scale_eq] using enclose_exact scale
  have first := enclose_exact x
  have step := (first.mul first).neg
  induction n with
  | zero =>
    simpa [states,term] using And.intro first (And.intro one (And.intro first one))
  | succ n ih =>
    obtain ⟨ts,tc,ss,cc⟩ := ih
    let k := n+1
    have snpos : 0<(2*k)*(2*k+1) := by dsimp only [k]; positivity
    have cnpos : 0<(2*k)*(2*k-1) := by apply Nat.mul_pos <;> dsimp only [k] <;> omega
    have sn := (ts.mul step).divNat snpos
    have cn := (tc.mul step).divNat cnpos
    have srec : term (decode x) 1 (n+1) = term (decode x) 1 n * (-(decode x*decode x)) /
        (((2*k)*(2*k+1):ℕ):ℝ) := by
      rw [advance]
      dsimp only [k]; push_cast; ring
    have crec : term (decode x) 0 (n+1) = term (decode x) 0 n * (-(decode x*decode x)) /
        (((2*k)*(2*k-1):ℕ):ℝ) := by
      rw [advance]
      rw [show 2*k-1=2*n+1 by dsimp only [k]; omega]
      dsimp only [k]; push_cast; ring
    rw [←srec] at sn
    rw [←crec] at cn
    refine ⟨sn,cn,?_,?_⟩
    · rw [Finset.sum_range_succ]
      exact ss.add sn
    · rw [Finset.sum_range_succ]
      exact cc.add cn

private theorem pad_valid {a : Iv} {p t : ℝ} (hp : a.Encloses p)
    (he : |t-p|≤1/295147905179352825856) : (pad a).Encloses t := by
  have unit : decode 1=1/295147905179352825856 := by norm_num [decode,realScale,scale]
  obtain ⟨lo,hi⟩ := abs_le.mp he
  change decode (a.lo-1)≤t ∧ t≤decode (a.hi+1)
  rw [decode_sub,decode_add,unit]
  exact ⟨by linarith only [hp.1,lo], by linarith only [hp.2,hi]⟩

/-- Actual sincos output, including every integer multiplication, division and
the final one-unit padding. The allowed domain contains each root-box angular midpoint. -/
theorem sincos_valid {x : Int} (hx : |decode x|≤4) :
    (sincos x).1.Encloses (sin (decode x)) ∧ (sincos x).2.Encloses (cos (decode x)) := by
  rw [implements]
  obtain ⟨_,_,s,c⟩ := state_valid x 19
  exact ⟨pad_valid s (sin_remainder hx),pad_valid c (cos_remainder hx)⟩

#print axioms sincos_valid
end
end FiniteGeometryTrig

