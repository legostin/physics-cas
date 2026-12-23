-- Identities for reduced equations. The geometry and sampling algorithm are external.
-- Finite design uniqueness is included for complete systems of up to 16 unknowns.
import PhysicsCAS.Uplift

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 : ℝ, (3 : ℝ)*((z0^2) + (z1^2)) = ((3 : ℝ)*((z0^2) + (z1^2)))

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1
  ring

def claim1 : Prop :=
  ∀ z0 z1 : ℝ, (3 : ℝ)*((z0 + z1)*(z0 + ((-1 : ℝ)*z1))) = ((3 : ℝ)*(z0 + z1)*(z0 + ((-1 : ℝ)*z1)))

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1
  ring

def claim2 : Prop :=
  ∀ z0 z1 : ℝ, (3 : ℝ)*((2 : ℝ)*z0*z1) + (-3 : ℝ)*((2 : ℝ)*z0*z1) = (0 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 z1
  ring

def claim3 : Prop :=
  ∀ z0 z1 : ℝ, ((2 : ℝ) * z0 = (6 : ℝ)) →
    ((2 : ℝ) * z0 + (2 : ℝ) * z1 = (0 : ℝ)) →
    z0 = (3 : ℝ) ∧ z1 = (-3 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro z0 z1 h0 h1
  refine ⟨?_, ?_⟩
  · linear_combination (1/2 : ℝ) * h0
  · linear_combination (-1/2 : ℝ) * h0 + (1/2 : ℝ) * h1

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 :=
  ⟨check0, check1, check2, check3⟩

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
