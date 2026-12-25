-- Polynomial identities, observation bounds and common-source reconstructions.
-- Differentiation, kernel completeness, compilation and plan enumeration are external.
import PhysicsCAS.Orbit

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ x0 x1 x2 t : ℝ, ((t + x0) + ((-1 : ℝ) * (t + x2))) - (x0 + ((-1 : ℝ) * x2)) = (0 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro x0 x1 x2 t
  ring

def claim1 : Prop :=
  ∀ x0 x1 x2 t : ℝ, (((-1 : ℝ) * ((t + x0) ^ 2)) + ((2 : ℝ) * (x1 + ((1/2 : ℝ) * (t ^ 2)) + (t * x0)))) - (((-1 : ℝ) * (x0 ^ 2)) + ((2 : ℝ) * x1)) = (0 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro x0 x1 x2 t
  ring

def claim2 : Prop :=
  ∀ x0 x1 x2 t : ℝ, (((t + x2) ^ 2) + ((t + x0) ^ 2) + ((-2 : ℝ) * (t + x2) * (t + x0))) - ((x2 ^ 2) + (x0 ^ 2) + ((-2 : ℝ) * x2 * x0)) = (0 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro x0 x1 x2 t
  ring

def claim3 : Prop :=
  ∀ x0 x1 x2 t : ℝ, (x1 + ((1/2 : ℝ) * (t ^ 2)) + (t * x0)) - x1 = (((1/2 : ℝ) * (t ^ 2)) + (t * x0))

private theorem check3 : claim3 := by
  unfold claim3
  intro x0 x1 x2 t
  ring

theorem constraints : ((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) :=
  ⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩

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
