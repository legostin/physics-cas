-- Compiled matrix inequalities or radial samples. Geometry and root isolation are external.
import PhysicsCAS.Causality

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  0 < (92160379/215330808 : ℝ) ∧ 0 < ((400 : ℝ)*(92160379/215330808 : ℝ)^6 + (100 : ℝ)*(92160379/215330808 : ℝ)^4 + (-1 : ℝ)*(92160379/215330808 : ℝ)^0) / ((400 : ℝ)*(92160379/215330808 : ℝ)^6) ∧ ((1 : ℝ)*(92160379/215330808 : ℝ)^0) / ((5 : ℝ)*(92160379/215330808 : ℝ)^4) > 0 ∧ (((10 : ℝ)*(92160379/215330808 : ℝ)^4 + (-1 : ℝ)*(92160379/215330808 : ℝ)^0) / ((10 : ℝ)*(92160379/215330808 : ℝ)^4) ≤ 0 ∨ ((10 : ℝ)*(92160379/215330808 : ℝ)^4 + (-1 : ℝ)*(92160379/215330808 : ℝ)^0) / ((10 : ℝ)*(92160379/215330808 : ℝ)^4) ≤ ((1 : ℝ)*(92160379/215330808 : ℝ)^0) / ((5 : ℝ)*(92160379/215330808 : ℝ)^4))

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  0 < (6692477/10276955 : ℝ) ∧ 0 < ((400 : ℝ)*(6692477/10276955 : ℝ)^6 + (100 : ℝ)*(6692477/10276955 : ℝ)^4 + (-1 : ℝ)*(6692477/10276955 : ℝ)^0) / ((400 : ℝ)*(6692477/10276955 : ℝ)^6) ∧ ((1 : ℝ)*(6692477/10276955 : ℝ)^0) / ((5 : ℝ)*(6692477/10276955 : ℝ)^4) > 0 ∧ (((10 : ℝ)*(6692477/10276955 : ℝ)^4 + (-1 : ℝ)*(6692477/10276955 : ℝ)^0) / ((10 : ℝ)*(6692477/10276955 : ℝ)^4) ≤ 0 ∨ ((10 : ℝ)*(6692477/10276955 : ℝ)^4 + (-1 : ℝ)*(6692477/10276955 : ℝ)^0) / ((10 : ℝ)*(6692477/10276955 : ℝ)^4) ≤ ((1 : ℝ)*(6692477/10276955 : ℝ)^0) / ((5 : ℝ)*(6692477/10276955 : ℝ)^4))

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  0 < (13028/7487 : ℝ) ∧ 0 < ((400 : ℝ)*(13028/7487 : ℝ)^6 + (100 : ℝ)*(13028/7487 : ℝ)^4 + (-1 : ℝ)*(13028/7487 : ℝ)^0) / ((400 : ℝ)*(13028/7487 : ℝ)^6) ∧ ((1 : ℝ)*(13028/7487 : ℝ)^0) / ((5 : ℝ)*(13028/7487 : ℝ)^4) > 0 ∧ ((1 : ℝ)*(13028/7487 : ℝ)^0) / ((5 : ℝ)*(13028/7487 : ℝ)^4) < ((10 : ℝ)*(13028/7487 : ℝ)^4 + (-1 : ℝ)*(13028/7487 : ℝ)^0) / ((10 : ℝ)*(13028/7487 : ℝ)^4)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

theorem constraints : claim0 ∧ claim1 ∧ claim2 :=
  ⟨check0, check1, check2⟩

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
