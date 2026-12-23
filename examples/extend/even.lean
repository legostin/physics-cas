-- Algebra after compilation. Root isolation and differential geometry are external.
import PhysicsCAS.Extend

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, ((390625 : ℝ) * z1 + (-6062500 : ℝ) * z3 = (0 : ℝ)) →
    ((121250 : ℝ) * z1 + (-2822700 : ℝ) * z3 + (-31250 : ℝ) * z4 = (15625 : ℝ)) →
    ((3650692 : ℝ) * z3 + (121250 : ℝ) * z4 = (0 : ℝ)) →
    (0 : ℝ) = 1

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (-194/9765625 : ℝ) * h0 + (1/15625 : ℝ) * h1 + (1/60625 : ℝ) * h2

theorem constraints : claim0 :=
  check0

end Generated
#print axioms Generated.constraints
#print axioms Extend.invisible
#print axioms Extend.margin
#print axioms Extend.tangent
#print axioms Extend.charges
#print axioms Extend.evenObstruction
#print axioms Extend.interval
#print axioms Extend.horizon
#print axioms Extend.gap
#print axioms Extend.fast
#print axioms Extend.angular
