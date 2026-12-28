-- Selected fixed and offset tests, compiled intercepts or slope coverage.
-- Data reduction, phase enclosures and construction of interval endpoints are external.
import PhysicsCAS.Holdout

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  0 ≤ (0 : ℝ) ∧ (0 : ℝ)^2+(0 : ℝ)^2 ≤ (0 : ℝ)^2

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  0 ≤ (7971290047/1000000000 : ℝ) ∧ (996/125 : ℝ)^2+(229/1000 : ℝ)^2 ≤ (7971290047/1000000000 : ℝ)^2

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  0 ≤ (2026388413/250000000 : ℝ) ∧ (81/10 : ℝ)^2+(3/10 : ℝ)^2 ≤ (2026388413/250000000 : ℝ)^2

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

theorem constraints : (claim0 ∧ (claim1 ∧ claim2)) :=
  ⟨check0, ⟨check1, check2⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms HoldoutLaw.chord
#print axioms HoldoutLaw.box
#print axioms HoldoutLaw.hit
#print axioms HoldoutLaw.miss
#print axioms HoldoutLaw.noShift
#print axioms HoldoutLaw.adjustment
#print axioms HoldoutLaw.inside
#print axioms HoldoutLaw.reciprocal
#print axioms HoldoutLaw.projection
#print axioms HoldoutLaw.product
#print axioms HoldoutLaw.forbidden
