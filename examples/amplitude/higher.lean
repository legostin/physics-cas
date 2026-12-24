-- Compiled kinematic identities. Enumeration and tensor reduction are external.
import PhysicsCAS.Amplitude

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z2 z3 z6 : ℝ, (1 : ℝ) * z2 = (0 : ℝ) →
    (1 : ℝ) * z3 = (1 : ℝ) →
    (1 : ℝ) * z6 = (0 : ℝ) →
    (-3 : ℝ) * z2 + (-3 : ℝ) * z3 + (1 : ℝ) * z6 = (0 : ℝ) →
    (0 : ℝ) = 1

private theorem check0 : claim0 := by
  unfold claim0
  intro z2 z3 z6 h0 h1 h2 h3
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h1 + (-1/3 : ℝ) * h2 + (1/3 : ℝ) * h3

def claim1 : Prop :=
  ∀ z3 z4 z5 z9 z10 z15 : ℝ, (1 : ℝ) * z3 = (0 : ℝ) →
    (1 : ℝ) * z5 = (-1 : ℝ) →
    (1 : ℝ) * z9 = (0 : ℝ) →
    (1 : ℝ) * z15 = (0 : ℝ) →
    (-3 : ℝ) * z3 + (-3 : ℝ) * z4 + (1 : ℝ) * z9 = (0 : ℝ) →
    (-2 : ℝ) * z9 + (-2 : ℝ) * z10 + (2 : ℝ) * z15 = (0 : ℝ) →
    (-3 : ℝ) * z4 + (-3 : ℝ) * z5 + (1 : ℝ) * z10 = (0 : ℝ) →
    (0 : ℝ) = 1

private theorem check1 : claim1 := by
  unfold claim1
  intro z3 z4 z5 z9 z10 z15 h0 h1 h2 h3 h4 h5 h6
  linear_combination (1 : ℝ) * h0 + (-1 : ℝ) * h1 + (-2/3 : ℝ) * h2 + (1/3 : ℝ) * h3 + (1/3 : ℝ) * h4 + (-1/6 : ℝ) * h5 + (-1/3 : ℝ) * h6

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
