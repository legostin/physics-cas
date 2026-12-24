-- Compiled kinematic identities. Enumeration and tensor reduction are external.
import PhysicsCAS.Amplitude

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ s u F K : ℝ, (F^2*(s^4*u^2 + 2*s^3*u^3 + s^2*u^4) + F*K*(2*s^2*u + 2*s*u^2) + K^2) = ((F*s*u*(s + u) + K)^2)

private theorem check0 : claim0 := by
  unfold claim0
  intros; ring

theorem constraints : claim0 :=
  check0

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
