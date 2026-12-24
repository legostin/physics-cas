-- Compiled kinematic identities. Enumeration and tensor reduction are external.
import PhysicsCAS.Amplitude

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (-721/800 : ℝ) < 0

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  (-739/100 : ℝ) < 0

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  ∀ z0 : ℝ, (81/800 : ℝ) * z0 ≤ (1/100 : ℝ) →
  (-81/80 : ℝ) * z0 ≤ (-721/800 : ℝ) →
  (0 : ℝ) ≤ (-641/800 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 h0 h1
  linear_combination (10 : ℝ) * h0 + (1 : ℝ) * h1

def claim3 : Prop :=
  (-641/800 : ℝ) < 0

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  ∀ z0 : ℝ, (81/128 : ℝ) * z0 ≤ (-739/100 : ℝ) →
  (-405/64 : ℝ) * z0 ≤ (24313/1300 : ℝ) →
  (0 : ℝ) ≤ (-71757/1300 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro z0 h0 h1
  linear_combination (10 : ℝ) * h0 + (1 : ℝ) * h1

def claim5 : Prop :=
  (-71757/1300 : ℝ) < 0

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

theorem constraints : ((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) :=
  ⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩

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
