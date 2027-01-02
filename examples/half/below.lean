import PhysicsCAS.Half
import Mathlib.Tactic.FinCases

noncomputable section
namespace Generated
open CopyBound CopyBound.Nearest CopyBound.Wave
open scoped Matrix
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000

theorem constraints : ¬ Half.Covers ((7071/10000 : ℝ)^2) ∧
    ∀ Q : Tensor, Fits Q → ((7071/10000 : ℝ)^2)*power Half.extreme < power (Half.extreme-Q) := by
  constructor
  · rw [Half.optimal]
    norm_num
  intro Q h
  apply lt_of_lt_of_le _ (show 3/2 ≤ power (Half.extreme-Q) from Half.sharp.2.2.2.2 ⟨Q,h,rfl⟩)
  rw [Half.sharp.2.2.1]
  norm_num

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
