import FiniteCoverError
import FiniteCoverChart
import FiniteGeometryTaylorRounding
import FiniteGeometryTaylorDomain

namespace FiniteCover
open SphereFive FiniteGeometry FiniteGeometryTaylor Real
noncomputable section

theorem widths_eq {b : Box} (hb : b.size=4) : (taylorData b).2 =
    #[widthInt b 0,widthInt b 1,widthInt b 2,widthInt b 3] := by
  obtain ⟨a,c,d,e,rfl⟩ : ∃ a c d e : Iv, b=#[a,c,d,e] := ⟨_,_,_,_,box_eta b hb⟩
  rfl

theorem actual_weights (b : Box) (i : Fin 7) :
    (taylorData b).1[i.val]!.wt = ![(1:Int),2,2,2,1,1,1] i := by
  fin_cases i <;> rfl

theorem actual_size (b : Box) : (taylorData b).1.size=7 := rfl

theorem offset_zero {b : Box} {x : Point} (hb : b.size=4) {j : Nat} (hj : 4≤j) :
    offset b x j=0 := by
  have h : ¬j<b.size := by omega
  simp [offset,coordinate,midpointReal,midpointInt,show ¬j<4 by omega,getElem!_neg b j h]
  change decode 0 = 0
  simp [decode]

theorem offset_bound {b : Box} {x : Point} (hx : Contains b x) (j : Nat) :
    |offset b x j|≤decode ((taylorData b).2[j]!) := by
  rw [widths_eq hx.1]
  by_cases hl : j<4
  · have h := width_valid b x hx ⟨j,hl⟩
    have e : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases e with rfl|rfl|rfl|rfl <;> exact h
  · rw [offset_zero hx.1 (by omega),abs_zero]
    have h : ¬j<(#[widthInt b 0,widthInt b 1,widthInt b 2,widthInt b 3]).size := by simpa using hl
    rw [getElem!_neg _ j h]
    norm_num [decode]

theorem actual_correlator_range {X : Config} (D : RootChart X) (i : Fin 7) :
    |correlator (coordinate (chartPoint D)) i.val|≤1 := by
  have hm : |D.m|≤1 := by rw [abs_of_nonneg D.mBound.1]; linarith only [D.mBound.2]
  have mulSin (x : ℝ) : |D.m*sin x|≤1 := by
    rw [abs_mul]
    simpa using mul_le_mul hm (abs_sin_le_one x) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  have mulCos (x : ℝ) : |D.m*cos x|≤1 := by
    rw [abs_mul]
    simpa using mul_le_mul hm (abs_cos_le_one x) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  fin_cases i
  · change |2*D.m^2-1|≤1
    have a : D.m≤1 := le_trans (le_abs_self _) hm
    have ha := mul_le_mul a a D.mBound.1 (by norm_num : (0:ℝ)≤1)
    exact abs_le.mpr ⟨by nlinarith only [sq_nonneg D.m],by nlinarith only [ha]⟩
  · change |-D.m*cos D.t|≤1
    simpa using mulCos D.t
  · exact mulSin _
  · exact mulSin _
  · exact (abs_neg _).le.trans (abs_sin_le_one _)
  · exact (abs_neg _).le.trans (abs_sin_le_one _)
  · exact (abs_neg _).le.trans (abs_cos_le_one _)

theorem mapped_intervals {b : Box} {x : Point} (hx : Contains b x)
    (hT : ∀ i : Fin 7, ValidTerm (taylorData b).1[i.val]! (i.val==0)
      (correlator (coordinate x) i.val) (correlator (midpointReal b) i.val) (offset b x))
    (hR : ∀ i : Fin 7, |correlator (coordinate x) i.val|≤1) (i : Fin 7) :
    ((taylorData b).1.map (fun r => domainIv r (taylorData b).2))[i.val]!.Encloses
      (correlator (coordinate x) i.val) := by
  have h : i.val < (taylorData b).1.size := i.isLt
  rw [getElem!_pos _ i.val (by simpa using h),Array.getElem_map]
  simpa only [getElem!_pos (taylorData b).1 i.val h] using
    domainIv_sound (hT i) (offset_bound hx) (hR i)

end
end FiniteCover
#print axioms FiniteCover.mapped_intervals

