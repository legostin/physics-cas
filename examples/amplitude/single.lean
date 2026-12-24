-- Compiled kinematic identities. Enumeration and tensor reduction are external.
import PhysicsCAS.Amplitude

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ s u F K : ℝ, (K^2) = (K^2)

private theorem check0 : claim0 := by
  unfold claim0
  intros; ring

def claim1 : Prop :=
  ∀ s u F K : ℝ, (F^2*(s^2*u/2 + s*u^2/2) - F^2*(s^2*u + s*u^2)/2 + F^2/4) = (F^2/4)

private theorem check1 : claim1 := by
  unfold claim1
  intros; ring

theorem constraints : (claim0 ∧ claim1) :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms Amplitude.product
#print axioms Amplitude.distinguish
#print axioms Amplitude.recover
#print axioms Amplitude.discriminant
#print axioms Amplitude.simpleZero
#print axioms Amplitude.noPair
#print axioms Amplitude.removeFF
#print axioms Amplitude.invisible
#print axioms Amplitude.contrast
