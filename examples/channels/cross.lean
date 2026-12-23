-- Polynomial realizations and projected powers, conditional on the mode assignments.
-- Classification, matching intervals and scattering numerics are external.
import PhysicsCAS.Channels

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (((2 : ℝ) + (z2^2) + ((4 : ℝ)*(z1^2)*(z0^2)))*((z0^2) + ((-1 : ℝ)*z3) + ((-2 : ℝ)*(z0^3)) + ((z1^2)*(z0^4))))+(((2 : ℝ) + (z2^2) + ((-6 : ℝ)*z0) + ((4 : ℝ)*(z1^2)*(z0^2)))*((z0^2) + ((-1 : ℝ)*z3) + ((-2 : ℝ)*(z0^3)) + ((z1^2)*(z0^4))))=((2 : ℝ)*((2 : ℝ) + (z2^2) + ((-3 : ℝ)*z0) + ((4 : ℝ)*(z1^2)*(z0^2)))*((z0^2) + ((-1 : ℝ)*z3) + ((-2 : ℝ)*(z0^3)) + ((z1^2)*(z0^4)))) ∧
    (((2 : ℝ) + (z2^2) + ((4 : ℝ)*(z1^2)*(z0^2)))*((z0^2) + ((-1 : ℝ)*z3) + ((-2 : ℝ)*(z0^3)) + ((z1^2)*(z0^4))))*(((2 : ℝ) + (z2^2) + ((-6 : ℝ)*z0) + ((4 : ℝ)*(z1^2)*(z0^2)))*((z0^2) + ((-1 : ℝ)*z3) + ((-2 : ℝ)*(z0^3)) + ((z1^2)*(z0^4))))-((2 : ℝ)*z1*z2*z0*((z0^2) + ((-1 : ℝ)*z3) + ((-2 : ℝ)*(z0^3)) + ((z1^2)*(z0^4))))^2=((((z0^2) + ((-1 : ℝ)*z3) + ((-2 : ℝ)*(z0^3)) + ((z1^2)*(z0^4)))^2)*((4 : ℝ) + (z2^4) + ((-12 : ℝ)*z0) + ((4 : ℝ)*(z2^2)) + ((-24 : ℝ)*(z1^2)*(z0^3)) + ((-6 : ℝ)*z0*(z2^2)) + ((16 : ℝ)*(z1^2)*(z0^2)) + ((16 : ℝ)*(z1^4)*(z0^4)) + ((4 : ℝ)*(z1^2)*(z2^2)*(z0^2))))

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 z3
  constructor <;> ring

def claim1 : Prop :=
  ∀ p0 p1 p2 : ℝ, ((3/13 : ℝ)*p1 + (10/13 : ℝ)*p2) = (28/33 : ℝ)*((15/19 : ℝ)*p0 + (4/19 : ℝ)*p1) + (-35/11 : ℝ)*((4/19 : ℝ)*p0 + (15/19 : ℝ)*p1) + (10/3 : ℝ)*((10/13 : ℝ)*p1 + (3/13 : ℝ)*p2)

private theorem check1 : claim1 := by
  unfold claim1
  intro p0 p1 p2
  ring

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
