-- Polynomial realizations and projected powers, conditional on the mode assignments.
-- Classification, matching intervals and scattering numerics are external.
import PhysicsCAS.Channels

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 : ℝ, ((12 : ℝ) + ((-1 : ℝ)*(z0^2)))+((8 : ℝ) + (z0^2))=(20 : ℝ) ∧
    ((12 : ℝ) + ((-1 : ℝ)*(z0^2)))*((8 : ℝ) + (z0^2))-((3 : ℝ)*z0)^2=((96 : ℝ) + ((-1 : ℝ)*(z0^4)) + ((-5 : ℝ)*(z0^2)))

private theorem check0 : claim0 := by
  unfold claim0
  intro z0
  constructor <;> ring

def claim1 : Prop :=
  ∀ z0 : ℝ, ((12 : ℝ) + (z0^2))+((8 : ℝ) + ((-1 : ℝ)*(z0^2)))=(20 : ℝ) ∧
    ((12 : ℝ) + (z0^2))*((8 : ℝ) + ((-1 : ℝ)*(z0^2)))-z0^2=((96 : ℝ) + ((-1 : ℝ)*(z0^4)) + ((-5 : ℝ)*(z0^2)))

private theorem check1 : claim1 := by
  unfold claim1
  intro z0
  constructor <;> ring

theorem constraints : claim0 ∧ claim1 :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms Channels.spectrum
#print axioms Channels.axial
#print axioms Channels.radial
#print axioms Channels.cancellation
#print axioms Channels.reciprocal
#print axioms Channels.power
#print axioms Channels.weights
#print axioms Channels.telescope
#print axioms Channels.nextPower
#print axioms Channels.difference
#print axioms Channels.latentError
#print axioms Channels.predictionError
#print axioms Channels.gain
#print axioms Channels.total
#print axioms Channels.obstruction
