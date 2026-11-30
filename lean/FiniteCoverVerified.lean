import FiniteCoverTree
import FiniteCoverTrigData

namespace FiniteCover

abbrev replayTest := exteriorWith cachedTrig.lookup potential

theorem replayTest_eq (b : Box) : replayTest b = exterior b := by
  have h : cachedTrig.lookup = sincos := funext (cachedTrig.lookup_correct cachedTrig_checked)
  rw [replayTest,h]

end FiniteCover

