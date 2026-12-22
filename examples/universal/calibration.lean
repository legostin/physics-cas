-- Cycle products, gains and membership for compiled intervals.
-- Projection, graph construction and combinatorial proof checking are external.
import PhysicsCAS.Universal

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (1 : ℝ) < (2 : ℝ) ∧
  (1 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (1 : ℝ) ∧
  (2 : ℝ) ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ (2 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

theorem constraints : claim0 :=
  check0

end Generated
#print axioms Generated.constraints
#print axioms Universal.transform
#print axioms Universal.linearCut
#print axioms Universal.segment
#print axioms Universal.cycle
#print axioms Universal.ordered
#print axioms Universal.distinct
