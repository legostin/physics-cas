-- Polynomial identities, observation bounds and common-source reconstructions.
-- Differentiation, kernel completeness, compilation and plan enumeration are external.
import PhysicsCAS.Orbit

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ x0 x1 x2 t : ℝ, x0 - x0 = (0 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro x0 x1 x2 t
  ring

def claim1 : Prop :=
  ∀ x0 x1 x2 t : ℝ, ((x1 + ((-1 : ℝ) * t * x0)) + ((t + x2) * x0)) - (x1 + (x2 * x0)) = (0 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro x0 x1 x2 t
  ring

def claim2 : Prop :=
  ∀ x0 x1 x2 t : ℝ, (x1 + ((-1 : ℝ) * t * x0)) - x1 = ((-1 : ℝ) * t * x0)

private theorem check2 : claim2 := by
  unfold claim2
  intro x0 x1 x2 t
  ring

theorem constraints : (claim0 ∧ (claim1 ∧ claim2)) :=
  ⟨check0, ⟨check1, check2⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms OrbitLaw.realize
#print axioms OrbitLaw.ray
#print axioms OrbitLaw.contrast
#print axioms OrbitLaw.rescale
#print axioms OrbitLaw.transfer
#print axioms OrbitLaw.material
#print axioms OrbitLaw.fractional
#print axioms OrbitLaw.span
#print axioms Calibrate.product
#print axioms Calibrate.lower
#print axioms Campaign.error
