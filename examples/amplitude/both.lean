-- Compiled kinematic identities. Enumeration and tensor reduction are external.
import PhysicsCAS.Amplitude

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ a b c d : ℝ → ℝ, DifferentiableAt ℝ (fun s => a s*d s-b s*c s) 0 →
  (∀ s : ℝ, a s*c s = 1 ∧ a s*d s+b s*c s = s*(s+1)*(1) ∧ b s*d s = s*(s+1)*(1)*(1)/2) → False

private theorem check0 : claim0 := by
  unfold claim0
  intro a b c d reg h
  exact Amplitude.noPair (1) (1) (by norm_num) a b c d reg h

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
