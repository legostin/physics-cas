-- Algebra after compilation. Root isolation and differential geometry are external.
import PhysicsCAS.Extend

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, ((1 : ℝ) * z3 + (1 : ℝ) * z4 + (1 : ℝ) * z5 = (1 : ℝ)) →
    ((2 : ℝ) * z3 + (1 : ℝ) * z4 = (1 : ℝ)) →
    ((2 : ℝ) * z3 = (3 : ℝ)) →
    ((2 : ℝ) * z5 = (2 : ℝ)) →
    (0 : ℝ) = 1

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2 h3
  linear_combination (2 : ℝ) * h0 + (-2 : ℝ) * h1 + (1 : ℝ) * h2 + (-1 : ℝ) * h3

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
