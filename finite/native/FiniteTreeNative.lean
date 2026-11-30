import FiniteCoverVerified

namespace FiveFiniteNative
open FiniteCover

/-- The driver decompresses the published subdivision, without altering its bytes. -/
def encoding : String := include_str "subdivision.txt"

/-- Keep elaboration of the proof separate from evaluation of the large closed Boolean. -/
@[irreducible] def accepted : Bool := walkWith replayTest [rootBox] encoding.toList

private theorem passed : accepted = true := by native_decide

private theorem specification : accepted = walkWith replayTest [rootBox] encoding.toList := by
  unfold accepted
  rfl

private theorem replay_tree : Cover replayTest rootBox :=
  @Cover.packed replayTest rootBox encoding (specification.symm.trans passed)

/-- The sole compiled decision is printed in the axiom report. -/
theorem tree : Cover exterior rootBox := by
  rw [← show replayTest = exterior from funext replayTest_eq]
  exact replay_tree

#print axioms tree
end FiveFiniteNative
