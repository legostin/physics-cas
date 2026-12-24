-- Polynomial equalities after kinematic reduction. Grid conversion and search are external.
import PhysicsCAS.Intensity

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 B : ℝ, (((0 : ℝ) + (1 : ℝ) * z0)^2 + ((1 : ℝ) + (1 : ℝ) * z1)^2 + B) - (((0 : ℝ) + (1 : ℝ) * z0)^2 + ((-1 : ℝ) + (1 : ℝ) * z1)^2 + B) = (0 : ℝ) + (4 : ℝ) * z1

private theorem check0 : claim0 := by
  unfold claim0
  intros; ring

def claim1 : Prop :=
  ∀ z0 z1 B : ℝ, (((1 : ℝ) + (1 : ℝ) * z0)^2 + ((0 : ℝ) + (1 : ℝ) * z1)^2 + B) - (((-1 : ℝ) + (1 : ℝ) * z0)^2 + ((0 : ℝ) + (1 : ℝ) * z1)^2 + B) = (0 : ℝ) + (4 : ℝ) * z0

private theorem check1 : claim1 := by
  unfold claim1
  intros; ring

theorem constraints : (claim0 ∧ claim1) :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms Intensity.midpoint
#print axioms Intensity.contrast
#print axioms Intensity.unique
