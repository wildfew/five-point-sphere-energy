import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FiniteGeometryAngles
open Real
noncomputable section

def directions (t B C : ℝ) : Fin 3 → ℝ :=
  ![π+t,π+t+(π/2+B),π+t-(π/2+C)]

structure Parameters (θ : Fin 3 → ℝ) where
  order : Equiv.Perm (Fin 3)
  t : ℝ
  B : ℝ
  C : ℝ
  sign : ℝ
  signSq : sign^2=1
  tBound : 0≤t ∧ t<13/4
  BBound : -3/16<B ∧ B<7/8
  CBound : -3/16<C ∧ C<7/8
  cosEq : ∀ i, cos (θ (order i))=cos (directions t B C i)
  sinEq : ∀ i, sin (θ (order i))=sign*sin (directions t B C i)

private def agrees (x y : ℝ) := cos x=cos y ∧ sin x=sin y
private theorem same (x : ℝ) : agrees x x := ⟨rfl,rfl⟩
private theorem addPeriod (x : ℝ) : agrees x (x+2*π) := by simp [agrees]
private theorem subPeriod (x : ℝ) : agrees x (x-2*π) := by simp [agrees]

private theorem permutation {i j k : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0=i ∧ σ 1=j ∧ σ 2=k := by
  let f : Fin 3→Fin 3 := ![i,j,k]
  have inj : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [f,Ne.symm]
  exact ⟨Equiv.ofBijective f inj.bijective_of_finite,rfl,rfl,rfl⟩

private theorem anchored {θ : Fin 3→ℝ} (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (a L R : ℝ) (hlo : 0≤a) (hhi : a≤2*π)
    (hL : -3/16<L-π/2 ∧ L-π/2<7/8) (hR : -3/16<R-π/2 ∧ R-π/2<7/8)
    (ha : agrees (θ i) a) (hb : agrees (θ j) (a+L)) (hc : agrees (θ k) (a-R)) :
    Nonempty (Parameters θ) := by
  by_cases h : π≤a
  · obtain ⟨σ,h₀,h₁,h₂⟩ := permutation hij hik hjk
    let t := a-π
    let B := L-π/2
    let C := R-π/2
    have E0 : directions t B C 0=a := by change π+(a-π)=a; ring
    have E1 : directions t B C 1=a+L := by change π+(a-π)+(π/2+(L-π/2))=a+L; ring
    have E2 : directions t B C 2=a-R := by change π+(a-π)-(π/2+(R-π/2))=a-R; ring
    refine ⟨⟨σ,t,B,C,1,by norm_num,⟨sub_nonneg.mpr h,by dsimp only [t]; linarith only [hhi,pi_lt_d2]⟩,hL,hR,?_,?_⟩⟩
    · intro d
      fin_cases d
      · change cos (θ (σ (0:Fin 3)))=cos (directions t B C (0:Fin 3))
        rw [h₀,E0]
        exact ha.1
      · change cos (θ (σ (1:Fin 3)))=cos (directions t B C (1:Fin 3))
        rw [h₁,E1]
        exact hb.1
      · change cos (θ (σ (2:Fin 3)))=cos (directions t B C (2:Fin 3))
        rw [h₂,E2]
        exact hc.1
    · intro d
      fin_cases d
      · change sin (θ (σ (0:Fin 3)))=(1:ℝ)*sin (directions t B C (0:Fin 3))
        rw [h₀,E0,one_mul]
        exact ha.2
      · change sin (θ (σ (1:Fin 3)))=(1:ℝ)*sin (directions t B C (1:Fin 3))
        rw [h₁,E1,one_mul]
        exact hb.2
      · change sin (θ (σ (2:Fin 3)))=(1:ℝ)*sin (directions t B C (2:Fin 3))
        rw [h₂,E2,one_mul]
        exact hc.2
  · obtain ⟨σ,h₀,h₁,h₂⟩ := permutation hik hij hjk.symm
    let t := π-a
    let B := R-π/2
    let C := L-π/2
    have E0 : directions t B C 0=2*π-a := by change π+(π-a)=_; ring
    have E1 : directions t B C 1=2*π-(a-R) := by change π+(π-a)+(π/2+(R-π/2))=_; ring
    have E2 : directions t B C 2=2*π-(a+L) := by change π+(π-a)-(π/2+(L-π/2))=_; ring
    refine ⟨⟨σ,t,B,C,-1,by norm_num,⟨by dsimp only [t]; linarith only [h],by dsimp only [t]; linarith only [hlo,pi_lt_d2]⟩,hR,hL,?_,?_⟩⟩
    · intro d
      fin_cases d
      · change cos (θ (σ (0:Fin 3)))=cos (directions t B C (0:Fin 3))
        rw [h₀,E0,cos_two_pi_sub]
        exact ha.1
      · change cos (θ (σ (1:Fin 3)))=cos (directions t B C (1:Fin 3))
        rw [h₁,E1,cos_two_pi_sub]
        exact hc.1
      · change cos (θ (σ (2:Fin 3)))=cos (directions t B C (2:Fin 3))
        rw [h₂,E2,cos_two_pi_sub]
        exact hb.1
    · intro d
      fin_cases d
      · change sin (θ (σ (0:Fin 3)))=(-1:ℝ)*sin (directions t B C (0:Fin 3))
        rw [h₀,E0,sin_two_pi_sub,neg_one_mul,neg_neg]
        exact ha.2
      · change sin (θ (σ (1:Fin 3)))=(-1:ℝ)*sin (directions t B C (1:Fin 3))
        rw [h₁,E1,sin_two_pi_sub,neg_one_mul,neg_neg]
        exact hc.2
      · change sin (θ (σ (2:Fin 3)))=(-1:ℝ)*sin (directions t B C (2:Fin 3))
        rw [h₂,E2,sin_two_pi_sub,neg_one_mul,neg_neg]
        exact hb.2

private theorem gap {t : ℝ} (ht : 0≤t) (hc : cos t<147/1000) : π/2-3/20<t := by
  by_contra! hh
  have hmon := Real.cos_le_cos_of_nonneg_of_le_pi ht (show π/2-3/20 ≤ π by linarith only [pi_pos]) hh
  rw [Real.cos_pi_div_two_sub] at hmon
  have hl := Real.sin_gt_sub_cube (x:=(3:ℝ)/20) (by norm_num) (by norm_num)
  linarith only [hl,hmon,hc]

/-- Sort the three azimuths and anchor their two shorter adjacent gaps.
Reflection replaces an angle by 2π minus itself, encoding the complete
four-dimensional root box even when the largest gaps tie. -/
theorem normalise (θ : Fin 3→ℝ) (ha : ∀ i, 0≤θ i ∧ θ i≤2*π)
    (hcos : ∀ i j, i≠j → cos (θ i-θ j)<147/1000) : Nonempty (Parameters θ) := by
  let σ := Tuple.sort θ
  let a := θ (σ 0)
  let b := θ (σ 1)
  let c := θ (σ 2)
  have ab : a≤b := Tuple.monotone_sort θ (by decide : (0:Fin 3)≤1)
  have bc : b≤c := Tuple.monotone_sort θ (by decide : (1:Fin 3)≤2)
  have n01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have n02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have n12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  let d := b-a
  let e := c-b
  let f := 2*π-c+a
  have dl : π/2-3/20<d := gap (sub_nonneg.mpr ab) (hcos _ _ n01.symm)
  have el : π/2-3/20<e := gap (sub_nonneg.mpr bc) (hcos _ _ n12.symm)
  have fl : π/2-3/20<f := by
    apply gap (show 0≤f by dsimp only [f,a,c]; linarith only [(ha (σ 2)).2,(ha (σ 0)).1])
    rw [show f=2*π-(c-a) by dsimp only [f]; ring,cos_two_pi_sub]
    exact hcos _ _ n02.symm
  have sum : d+e+f=2*π := by dsimp only [d,e,f]; ring
  have bounds {u v w : ℝ} (hu : π/2-3/20<u) (hv : π/2-3/20<v)
      (hw : u≤w) (ss : u+v+w=2*π) : -3/16<u-π/2 ∧ u-π/2<7/8 := by
    constructor <;> linarith only [hu,hv,hw,ss,pi_lt_d2]
  by_cases hd : d≤f
  · by_cases he : e≤f
    · apply anchored (σ 1) (σ 2) (σ 0) n12 n01.symm n02.symm b e d (ha _).1 (ha _).2
        (bounds el dl he (by linarith only [sum])) (bounds dl el hd sum) (same _)
      · change agrees c (b+(c-b)); rw [show b+(c-b)=c by ring]; exact same _
      · change agrees a (b-(b-a)); rw [show b-(b-a)=a by ring]; exact same _
    · have de : d≤e := hd.trans (le_of_not_ge he)
      apply anchored (σ 0) (σ 1) (σ 2) n01 n02 n12 a d f (ha _).1 (ha _).2
        (bounds dl fl de (by linarith only [sum])) (bounds fl dl (le_of_not_ge he) (by linarith only [sum])) (same _)
      · change agrees b (a+(b-a)); rw [show a+(b-a)=b by ring]; exact same _
      · change agrees c (a-(2*π-c+a)); rw [show a-(2*π-c+a)=c-2*π by ring]; exact subPeriod _
  · by_cases he : e≤d
    · apply anchored (σ 2) (σ 0) (σ 1) n02.symm n12.symm n01 c f e (ha _).1 (ha _).2
        (bounds fl el (le_of_not_ge hd) (by linarith only [sum])) (bounds el fl he (by linarith only [sum])) (same _)
      · change agrees a (c+(2*π-c+a)); rw [show c+(2*π-c+a)=a+2*π by ring]; exact addPeriod _
      · change agrees b (c-(c-b)); rw [show c-(c-b)=b by ring]; exact same _
    · have hd' : d≤e := le_of_not_ge he
      have hf' : f≤e := (le_of_not_ge hd).trans hd'
      apply anchored (σ 0) (σ 1) (σ 2) n01 n02 n12 a d f (ha _).1 (ha _).2
        (bounds dl fl hd' (by linarith only [sum])) (bounds fl dl hf' (by linarith only [sum])) (same _)
      · change agrees b (a+(b-a)); rw [show a+(b-a)=b by ring]; exact same _
      · change agrees c (a-(2*π-c+a)); rw [show a-(2*π-c+a)=c-2*π by ring]; exact subPeriod _

#print axioms normalise
end
end FiniteGeometryAngles

