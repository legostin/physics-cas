-- Identities for reduced equations. The geometry and sampling algorithm are external.
-- Finite design uniqueness is included for complete systems of up to 16 unknowns.
import PhysicsCAS.Uplift

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  0 < (4 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 : ℝ, ((4 : ℝ) * z0 + (4 : ℝ) * z2 = (0 : ℝ)) →
    ((-4 : ℝ) * z0 + (4 : ℝ) * z2 = (48 : ℝ)) →
    (4 : ℝ) * z0 ≤ 0

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 z2 z3 z4 z5 z6 h0 h1
  linarith

theorem constraints : claim0 ∧ claim1 :=
  ⟨check0, check1⟩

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
