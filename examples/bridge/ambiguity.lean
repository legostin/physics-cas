-- Frozen predictions on rational data for the best map. Search and units are external.
import PhysicsCAS.Bridge

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ((16 : ℝ) ≤ (1 : ℝ) * ((1 / ((1 : ℝ)))) * (((1 : ℝ) * ((1 : ℝ) * (16 : ℝ)))) ∧ (1 : ℝ) * ((1 / ((1 : ℝ)))) * (((1 : ℝ) * ((1 : ℝ) * (16 : ℝ)))) ≤ (16 : ℝ)) ∧
  ((4 : ℝ) ≤ (1 : ℝ) * ((1 / ((4 : ℝ)))) * (((1 : ℝ) * ((1 : ℝ) * (16 : ℝ)))) ∧ (1 : ℝ) * ((1 / ((4 : ℝ)))) * (((1 : ℝ) * ((1 : ℝ) * (16 : ℝ)))) ≤ (4 : ℝ)) ∧
  ((9 : ℝ) ≤ (1 : ℝ) * ((1 / ((1 : ℝ)))) * (((1 : ℝ) * ((1 : ℝ) * (9 : ℝ)))) ∧ (1 : ℝ) * ((1 / ((1 : ℝ)))) * (((1 : ℝ) * ((1 : ℝ) * (9 : ℝ)))) ≤ (9 : ℝ)) ∧
  ((9 : ℝ) ≤ (1 : ℝ) * ((1 / ((4 : ℝ)))) * (((1 : ℝ) * ((1 : ℝ) * (36 : ℝ)))) ∧ (1 : ℝ) * ((1 / ((4 : ℝ)))) * (((1 : ℝ) * ((1 : ℝ) * (36 : ℝ)))) ≤ (9 : ℝ))

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  ((25 : ℝ) ≤ (1 : ℝ) * ((1 / ((1 : ℝ)))) * (((1 : ℝ) * ((1 : ℝ) * (25 : ℝ)))) ∧ (1 : ℝ) * ((1 / ((1 : ℝ)))) * (((1 : ℝ) * ((1 : ℝ) * (25 : ℝ)))) ≤ (25 : ℝ)) ∧
  ((9 : ℝ) ≤ (1 : ℝ) * ((1 / ((9 : ℝ)))) * (((1 : ℝ) * ((1 : ℝ) * (81 : ℝ)))) ∧ (1 : ℝ) * ((1 / ((9 : ℝ)))) * (((1 : ℝ) * ((1 : ℝ) * (81 : ℝ)))) ≤ (9 : ℝ)) ∧
  ((16 : ℝ) ≤ (1 : ℝ) * ((1 / ((4 : ℝ)))) * (((1 : ℝ) * ((1 : ℝ) * (64 : ℝ)))) ∧ (1 : ℝ) * ((1 / ((4 : ℝ)))) * (((1 : ℝ) * ((1 : ℝ) * (64 : ℝ)))) ≤ (16 : ℝ)) ∧
  ((1 : ℝ) * ((1 / ((9 : ℝ)))) * (((1 : ℝ) * ((1 : ℝ) * (3 : ℝ)))) < (4 : ℝ))

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  ((1 : ℝ) * ((1 / ((1 : ℝ)))) * (((1 : ℝ) * ((1 : ℝ) * (17 : ℝ)))) < (36 : ℝ))

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

theorem constraints : (claim0 ∧ (claim1 ∧ claim2)) :=
  ⟨check0, ⟨check1, check2⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Bridge.minimax
#print axioms Bridge.contact
#print axioms Bridge.dominance
#print axioms Bridge.superposition
#print axioms Bridge.relative
#print axioms Bridge.cancellation
#print axioms Bridge.reduced
#print axioms Bridge.correction
#print axioms Bridge.rectangle
