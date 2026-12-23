-- Compiled matrix inequalities or radial samples. Geometry and root isolation are external.
import PhysicsCAS.Causality

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (0 : ℝ)^2 + (1 : ℝ)^2 + (0 : ℝ)^2 = 1 ∧ (15/16 : ℝ) * (17/15 : ℝ) * (17/15 : ℝ) + (-1/4 : ℝ) * (17/15 : ℝ) * ((1 : ℝ)*(1 : ℝ)) + (1 : ℝ) * (1 : ℝ) * (1 : ℝ) + (-1/8 : ℝ) * (1 : ℝ) * ((-1 : ℝ)*(17/15 : ℝ)) + (-1 : ℝ) * ((-1 : ℝ)*(17/15 : ℝ)) * ((-1 : ℝ)*(17/15 : ℝ)) + (-17/16 : ℝ) * ((1 : ℝ)*(1 : ℝ)) * ((1 : ℝ)*(1 : ℝ)) = (-64/225 : ℝ) ∧ (-64/225 : ℝ) < 0

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (15/91 : ℝ) * (z0^2 + z1^2 + z2^2 + z3^2 + z4^2 + z5^2) ≤ (15/16 : ℝ) * z0 * z0 + (1 : ℝ) * z1 * z1 + (1 : ℝ) * z2 * z2 + (1 : ℝ) * z3 * z3 + (1 : ℝ) * z4 * z4 + (1 : ℝ) * z5 * z5

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 z2 z3 z4 z5
  apply sub_nonneg.mp
  rw [show ((15/16 : ℝ) * z0 * z0 + (1 : ℝ) * z1 * z1 + (1 : ℝ) * z2 * z2 + (1 : ℝ) * z3 * z3 + (1 : ℝ) * z4 * z4 + (1 : ℝ) * z5 * z5) - ((15/91 : ℝ) * (z0^2 + z1^2 + z2^2 + z3^2 + z4^2 + z5^2)) = (1125/1456 : ℝ) * ((1 : ℝ) * z0)^2 + (76/91 : ℝ) * ((1 : ℝ) * z1)^2 + (76/91 : ℝ) * ((1 : ℝ) * z2)^2 + (76/91 : ℝ) * ((1 : ℝ) * z3)^2 + (76/91 : ℝ) * ((1 : ℝ) * z4)^2 + (76/91 : ℝ) * ((1 : ℝ) * z5)^2 by ring]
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
