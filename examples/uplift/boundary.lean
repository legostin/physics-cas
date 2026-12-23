-- Identities for reduced equations. The geometry and sampling algorithm are external.
-- Finite design uniqueness is included for complete systems of up to 16 unknowns.
import PhysicsCAS.Uplift

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ x : ℝ, 0 < x → 0 < Uplift.lapse (21/20 : ℝ) (21/320 : ℝ) x → (21/320 : ℝ) < (21/20 : ℝ)*x^4

private theorem check0 : claim0 := by
  unfold claim0
  intro x hx hp
  exact Uplift.threshold (by norm_num) (by norm_num) hx hp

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
