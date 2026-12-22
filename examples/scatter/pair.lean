-- Power factor identities, selected intervals and strict gaps.
-- Physical reduction, profile enumeration and plan selection are external.
import PhysicsCAS.Scatter

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 : ℝ, ((-1/5 : ℝ) * z0^2 + (8/15 : ℝ) * z0^1 + (-1/3 : ℝ)) * ((-1/3 : ℝ) * z0^2 + (8/15 : ℝ) * z0^1 + (-1/5 : ℝ)) = ((1/15 : ℝ) * z0^4 + (-64/225 : ℝ) * z0^3 + (98/225 : ℝ) * z0^2 + (-64/225 : ℝ) * z0^1 + (1/15 : ℝ))

private theorem check0 : claim0 := by
  unfold claim0
  intro z0
  ring

def claim1 : Prop :=
  ∀ z0 : ℝ, ((1/5 : ℝ) * z0^2 + (-8/15 : ℝ) * z0^1 + (1/3 : ℝ)) * ((1/3 : ℝ) * z0^2 + (-8/15 : ℝ) * z0^1 + (1/5 : ℝ)) = ((1/15 : ℝ) * z0^4 + (-64/225 : ℝ) * z0^3 + (98/225 : ℝ) * z0^2 + (-64/225 : ℝ) * z0^1 + (1/15 : ℝ))

private theorem check1 : claim1 := by
  unfold claim1
  intro z0
  ring

def claim2 : Prop :=
  ∀ z0 : ℝ, ((1/15 : ℝ) * z0^2 + (-4/15 : ℝ) * z0^1 + (1 : ℝ)) * ((1 : ℝ) * z0^2 + (-4/15 : ℝ) * z0^1 + (1/15 : ℝ)) = ((1/15 : ℝ) * z0^4 + (-64/225 : ℝ) * z0^3 + (242/225 : ℝ) * z0^2 + (-64/225 : ℝ) * z0^1 + (1/15 : ℝ))

private theorem check2 : claim2 := by
  unfold claim2
  intro z0
  ring

def claim3 : Prop :=
  ∀ y : ℝ, |y-(-4/5 : ℝ)| ≤ (1/100 : ℝ) → (-81/100 : ℝ) ≤ y ∧ y ≤ (-79/100 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro y h
  obtain ⟨a,b⟩ := abs_le.mp h
  constructor
  · linear_combination a
  · linear_combination b

def claim4 : Prop :=
  ∀ y : ℝ, |y-(4/5 : ℝ)| ≤ (1/100 : ℝ) → (79/100 : ℝ) ≤ y ∧ y ≤ (81/100 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro y h
  obtain ⟨a,b⟩ := abs_le.mp h
  constructor
  · linear_combination a
  · linear_combination b

def claim5 : Prop :=
  (-79/100 : ℝ) < (79/100 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

theorem constraints : ((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) :=
  ⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Scatter.interface
#print axioms Scatter.balance
#print axioms Scatter.strip
#print axioms Scatter.recover
#print axioms Scatter.shorter
#print axioms Scatter.independent
#print axioms Scatter.interpolate
#print axioms Scatter.twoRadii
#print axioms Scatter.metric
#print axioms Scatter.boundary
#print axioms Scatter.dual
#print axioms Scatter.window
