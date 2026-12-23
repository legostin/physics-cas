-- Compiled matrix inequalities or radial samples. Geometry and root isolation are external.
import PhysicsCAS.Causality

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  0 < (195/2911 : ℝ) ∧ 0 < ((4 : ℝ)*(195/2911 : ℝ)^2 + (-8 : ℝ)*(195/2911 : ℝ)^1 + (1 : ℝ)*(195/2911 : ℝ)^0) / ((4 : ℝ)*(195/2911 : ℝ)^2) ∧ ((0 : ℝ)*(195/2911 : ℝ)^0) / ((1 : ℝ)*(195/2911 : ℝ)^0) = 0 ∧ ((0 : ℝ)*(195/2911 : ℝ)^0) / ((1 : ℝ)*(195/2911 : ℝ)^0) < ((1 : ℝ)*(195/2911 : ℝ)^0) / ((1 : ℝ)*(195/2911 : ℝ)^0) ∧ 0 < ((1 : ℝ)*(195/2911 : ℝ)^0) / ((1 : ℝ)*(195/2911 : ℝ)^0) ∧ 1 ≤ (1 : ℝ) ∧ (1-(1 : ℝ))*(((1 : ℝ)*(195/2911 : ℝ)^0) / ((1 : ℝ)*(195/2911 : ℝ)^0)) = ((0 : ℝ)*(195/2911 : ℝ)^0) / ((1 : ℝ)*(195/2911 : ℝ)^0)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  0 < (8343/2911 : ℝ) ∧ 0 < ((4 : ℝ)*(8343/2911 : ℝ)^2 + (-8 : ℝ)*(8343/2911 : ℝ)^1 + (1 : ℝ)*(8343/2911 : ℝ)^0) / ((4 : ℝ)*(8343/2911 : ℝ)^2) ∧ ((0 : ℝ)*(8343/2911 : ℝ)^0) / ((1 : ℝ)*(8343/2911 : ℝ)^0) = 0 ∧ ((0 : ℝ)*(8343/2911 : ℝ)^0) / ((1 : ℝ)*(8343/2911 : ℝ)^0) < ((1 : ℝ)*(8343/2911 : ℝ)^0) / ((1 : ℝ)*(8343/2911 : ℝ)^0) ∧ 0 < ((1 : ℝ)*(8343/2911 : ℝ)^0) / ((1 : ℝ)*(8343/2911 : ℝ)^0) ∧ 1 ≤ (1 : ℝ) ∧ (1-(1 : ℝ))*(((1 : ℝ)*(8343/2911 : ℝ)^0) / ((1 : ℝ)*(8343/2911 : ℝ)^0)) = ((0 : ℝ)*(8343/2911 : ℝ)^0) / ((1 : ℝ)*(8343/2911 : ℝ)^0)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

theorem constraints : claim0 ∧ claim1 :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms Causality.trial
#print axioms Causality.scaledTrial
#print axioms Causality.lower
#print axioms Causality.slope
#print axioms Causality.circle
#print axioms Causality.path
#print axioms Causality.cauchy
#print axioms Causality.fibre
#print axioms Causality.realization
