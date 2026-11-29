import GroundUpper
import PhaseBracket
import PhaseOptimizers

open FiveScale
namespace FivePhase
noncomputable section

/-- The limiting function for the two physical scales, with equal weights. -/
theorem criticalValue_eq_ground (c : ℝ) : criticalValue c 1 = ground c := by
  simp [criticalValue, profile, ground, values, energy]

theorem physical_minimum {c : ℝ} (hc : 0<c) :
    criticalValue c 1 = min (squareGround c) 10 := by
  rw [criticalValue_eq_ground,ground_eq_min_square_ten hc]

theorem physical_finite_attainment {c a b : ℝ} (hc : 0<c) (ha : 0≤a) (hb : 0≤b) :
    profile c 1 a b = criticalValue c 1 ↔ squareGround c ≤ 10 ∧ a=depth c ∧ b=depth c := by
  simpa [profile,energy,criticalValue_eq_ground] using finite_attainment_iff hc ha hb

/-- The unique physical crossing, the rational enclosure, both open phases and
both one-sided derivatives appear in the same statement. -/
theorem physical_first_order_transition :
    ∃! c : ℝ,
      12773629/100000000 < c ∧ c < 12773632/100000000 ∧
      squareGround c = 10 ∧ criticalValue c 1 = 10 ∧
      (∀ t, 0<t → t<c → criticalValue t 1 = squareGround t ∧ criticalValue t 1 < 10) ∧
      (∀ t, c<t → criticalValue t 1 = 10 ∧ 10 < squareGround t) ∧
      ∃ m : ℝ, m = 4*(depth c)^2*Real.exp (c*depth c*depth c) ∧ 0<m ∧
        HasDerivWithinAt (fun t => criticalValue t 1) m (Set.Iic c) c ∧
        HasDerivWithinAt (fun t => criticalValue t 1) 0 (Set.Ici c) c := by
  obtain ⟨c,⟨hc,hcE,hleft,hright⟩,hu⟩ := unique_phase_transition
  obtain ⟨q,hq,_⟩ := root_existsUnique
  obtain ⟨hcq,_,_,heq⟩ := crossing_from_root hq.1.1 hq.1.2 hq.2
  obtain ⟨_,_,hl,hr⟩ := certified_crossing_bounds hq.1.1 hq.1.2 hq.2
  have hqeq : q/(2*(-Real.log q)*(3/2-q))=c :=
    squareGround_strictMono.injOn hcq hc (heq.trans hcE.symm)
  rw [hqeq] at hl hr
  have he := ground_eq_min_square_ten hc
  rw [hcE,min_self] at he
  obtain ⟨hpos,hsl,hsr⟩ := distinct_one_sided_slopes hc hcE
  simp only [criticalValue_eq_ground]
  refine ⟨c,⟨hl,hr,hcE,he,hleft,hright,_,rfl,hpos,hsl,hsr⟩,?_⟩
  rintro d ⟨hd,_,hed,_,_,_,_⟩
  have hdpos : 0<d := lt_trans (by norm_num : (0:ℝ)<12773629/100000000) hd
  exact squareGround_strictMono.injOn hdpos hc (hed.trans hcE.symm)

end
end FivePhase

#print axioms FivePhase.physical_first_order_transition
#print axioms FivePhase.physical_finite_attainment

