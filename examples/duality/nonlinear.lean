-- Polynomial identities for rational maps or a compiled obstruction.
-- Search completeness, the perturbation model and numerical probes are external.
import PhysicsCAS.Duality

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ x : ℝ, ((1 : ℝ)*x^3 + (1 : ℝ)*x^1) * ((2 : ℝ)*x^1) = (1 : ℝ) * ((2 : ℝ)*((1 : ℝ)*x^2)^2 + (2 : ℝ)*((1 : ℝ)*x^2)^1) ∧
    ((1 : ℝ)*x^4 + (1 : ℝ)*x^2) = (1 : ℝ)^2 * ((1 : ℝ)*((1 : ℝ)*x^2)^2 + (1 : ℝ)*((1 : ℝ)*x^2)^1)

private theorem check0 : claim0 := by
  unfold claim0
  intro x
  constructor <;> ring

def claim1 : Prop :=
  ∀ x : ℝ, ((1 : ℝ)*x^3 + (1 : ℝ)*x^1) * ((-2 : ℝ)*x^1) = (-1 : ℝ) * ((2 : ℝ)*((-1 : ℝ)*x^2 + (-1 : ℝ))^2 + (2 : ℝ)*((-1 : ℝ)*x^2 + (-1 : ℝ))^1) ∧
    ((1 : ℝ)*x^4 + (1 : ℝ)*x^2) = (-1 : ℝ)^2 * ((1 : ℝ)*((-1 : ℝ)*x^2 + (-1 : ℝ))^2 + (1 : ℝ)*((-1 : ℝ)*x^2 + (-1 : ℝ))^1)

private theorem check1 : claim1 := by
  unfold claim1
  intro x
  constructor <;> ring

theorem constraints : claim0 ∧ claim1 :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms Duality.pullback
#print axioms Duality.amplitude
#print axioms Duality.geometry
#print axioms Duality.transport
#print axioms Duality.exterior
#print axioms Duality.angular
#print axioms Duality.cross
#print axioms Duality.selected
#print axioms Duality.ladder
#print axioms Duality.recover
#print axioms Duality.five
#print axioms Duality.identify
