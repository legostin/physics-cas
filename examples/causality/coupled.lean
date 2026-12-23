-- Compiled matrix inequalities or radial samples. Geometry and root isolation are external.
import PhysicsCAS.Causality

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 : ℝ, (1/2 : ℝ) * (z0^2 + z1^2) ≤ (1 : ℝ) * z0 * z0 + (1 : ℝ) * z1 * z1

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1
  apply sub_nonneg.mp
  rw [show ((1 : ℝ) * z0 * z0 + (1 : ℝ) * z1 * z1) - ((1/2 : ℝ) * (z0^2 + z1^2)) = (1/2 : ℝ) * ((1 : ℝ) * z0)^2 + (1/2 : ℝ) * ((1 : ℝ) * z1)^2 by ring]
  positivity

def claim1 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ, (0 : ℝ) ≤ (1 : ℝ) * z0 * z0 + (2 : ℝ) * z0 * z4 + (1 : ℝ) * z4 * z4

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11
  apply sub_nonneg.mp
  rw [show ((1 : ℝ) * z0 * z0 + (2 : ℝ) * z0 * z4 + (1 : ℝ) * z4 * z4) - ((0 : ℝ)) = (1 : ℝ) * ((1 : ℝ) * z0 + (1 : ℝ) * z4)^2 by ring]
  positivity

theorem constraints : claim0 ∧ claim1 :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms Causality.trial
#print axioms Causality.scaledTrial
#print axioms Causality.lower
#print axioms Causality.slope
#print axioms Causality.circle
#print axioms Causality.path
#print axioms Causality.cauchy
#print axioms Causality.fibre
#print axioms Causality.realization
