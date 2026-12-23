-- Identities for reduced equations. The geometry and sampling algorithm are external.
-- Finite design uniqueness is included for complete systems of up to 16 unknowns.
import PhysicsCAS.Uplift

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 : ℝ, ((1 : ℝ) * z0 = (3 : ℝ)) →
    ((2 : ℝ) * z0 = (0 : ℝ)) →
    (0 : ℝ) = 1

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 h0 h1
  linear_combination (1/3 : ℝ) * h0 + (-1/6 : ℝ) * h1

theorem constraints : claim0 :=
  check0

end Generated
#print axioms Generated.constraints
#print axioms Uplift.dimension
#print axioms Uplift.gram
#print axioms Uplift.normBound
#print axioms Uplift.polar
#print axioms Uplift.cubic
#print axioms Uplift.gauge
#print axioms Uplift.single
#print axioms Uplift.freeze
#print axioms Uplift.cone
#print axioms Uplift.necessary
#print axioms Uplift.exclude
#print axioms Uplift.threshold
#print axioms Uplift.magnetic
