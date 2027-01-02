import PhysicsCAS.Copies
import Mathlib.Tactic.FinCases

noncomputable section
namespace Generated
open CopyBound CopyBound.Nearest CopyBound.Wave
open scoped Matrix
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000

theorem constraints : FieldBounds (1 : ℝ) (3/10 : ℝ) (68045590750235304936767773556827387332261/174224571863520493293247799005065324265472 : ℝ) (34839342464120739516602786445298206645466745/89202980794122492566142873090593446023921664 : ℝ) := by
  apply field_window (l:=(30970484535357/35184372088832 : ℝ)) (u:=(247763876282857/281474976710656 : ℝ))
  all_goals norm_num [budget,floorAt]

end Generated

#print axioms Generated.constraints
#print axioms CopyBound.test
#print axioms CopyBound.pivot
#print axioms CopyBound.no_pivot
#print axioms CopyBound.Cubic.criterion
#print axioms CopyBound.Wave.invisible
#print axioms CopyBound.Wave.single
#print axioms CopyBound.Wave.boost
#print axioms CopyBound.Nearest.exact_distance
#print axioms CopyBound.Nearest.criterion
#print axioms CopyBound.Nearest.peak_bounds
#print axioms CopyBound.Nearest.relative
#print axioms CopyBound.Nearest.peak_frame
#print axioms CopyBound.Nearest.equality
#print axioms CopyBound.sharp
#print axioms CopyBound.fields
#print axioms CopyBound.demands
