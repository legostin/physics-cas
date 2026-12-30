-- The main negative-coupling cases include the exact exponential theorem.
-- Mask recognition, root reduction and the other sign tests are external.
import PhysicsCAS.Polygon

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

def claim0 : Prop :=
  2≤8*1 ∧ 8*1≤62

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

theorem constraints : claim0 :=
  check0

end Generated
#print axioms Generated.constraints
#print axioms Polygon.mean
#print axioms Polygon.pure
#print axioms Polygon.half
#print axioms Polygon.walk
#print axioms Polygon.walk_nonneg
#print axioms Polygon.below
#print axioms Polygon.path
#print axioms Polygon.leading
#print axioms Polygon.node
#print axioms Polygon.series_node
#print axioms Polygon.series
#print axioms Polygon.step_sign
#print axioms Polygon.response_bound
#print axioms Polygon.partialA
#print axioms Polygon.partialB
#print axioms Polygon.first_paired
#print axioms Polygon.mixed_paired
#print axioms Polygon.unchanged
#print axioms Polygon.mixing
#print axioms Polygon.tangent
#print axioms Polygon.rotation
#print axioms Polygon.invariant
#print axioms Polygon.rotation_angle
#print axioms Polygon.prime_counts
#print axioms Polygon.prime_moment
#print axioms Polygon.increase
#print axioms Polygon.uniform
#print axioms Polygon.window
#print axioms Polygon.conic
#print axioms Polygon.quadratic
#print axioms Polygon.generators
