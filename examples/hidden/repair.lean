-- Compiled linear systems and sufficient bounds. Field reduction is external.
import PhysicsCAS.Hidden

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 : ℝ, ((1 : ℝ) * z0 = (1 : ℝ)) →
    ((1 : ℝ) * z0 + (1 : ℝ) * z1 = (1 : ℝ)) →
    z0 = (1 : ℝ) ∧ z1 = (0 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 h0 h1
  refine ⟨?_, ?_⟩
  · linear_combination (1 : ℝ) * h0
  · linear_combination (-1 : ℝ) * h0 + (1 : ℝ) * h1

def claim1 : Prop :=
  (1 : ℝ) * (1 : ℝ) = (1 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (-1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) = (0 : ℝ) ∧
    (1 : ℝ) * (1 : ℝ) = (1 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  ∀ z0 z1 : ℝ, (0 : ℝ) ≤ (1 : ℝ) * z0 * z0 + (1 : ℝ) * z1 * z1

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 z1
  apply sub_nonneg.mp
  rw [show ((1 : ℝ) * z0 * z0 + (1 : ℝ) * z1 * z1) - ((0 : ℝ)) = (1 : ℝ) * ((1 : ℝ) * z0)^2 + (1 : ℝ) * ((1 : ℝ) * z1)^2 by ring]
  positivity

def claim3 : Prop :=
  ∀ z0 z1 : ℝ, (0 : ℝ) ≤ (0 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro z0 z1
  apply le_of_eq
  ring

def claim4 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ, (0 : ℝ) ≤ (0 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11
  apply le_of_eq
  ring

def claim5 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ, (0 : ℝ) ≤ (0 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11
  apply le_of_eq
  ring

def claim6 : Prop :=
  0 < (1/8 : ℝ) ∧
    0 < (1 : ℝ) ∧
    (1 : ℝ) < (2 : ℝ) ∧
    (2 : ℝ) ≤ (2 : ℝ) ∧
    (1 : ℝ)*(14*(1 + (2 : ℝ)*(1/8 : ℝ)^2)*(1/8 : ℝ)^2 + 44*(2 : ℝ)*(1/8 : ℝ)^4) < 1 ∧
    0 < ((2 : ℝ) - 4*(2 : ℝ)^2*(1/8 : ℝ)^2) ∧
    0 < (1 - 4*(2 : ℝ)*(1 : ℝ)*(1/8 : ℝ)^4 - 6*(1 + (2 : ℝ)*(1/8 : ℝ)^2)*(1 : ℝ)*(1/8 : ℝ)^2) ∧
    (1 : ℝ)*(1 + (2 : ℝ)*(1/8 : ℝ)^2)^2 < ((2 : ℝ) - 4*(2 : ℝ)^2*(1/8 : ℝ)^2)*(1 - 4*(2 : ℝ)*(1 : ℝ)*(1/8 : ℝ)^4 - 6*(1 + (2 : ℝ)*(1/8 : ℝ)^2)*(1 : ℝ)*(1/8 : ℝ)^2)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 ∧ claim4 ∧ claim5 ∧ claim6 :=
  ⟨check0, check1, check2, check3, check4, check5, check6⟩

end Generated
#print axioms Generated.constraints
#print axioms Hidden.midpoint
#print axioms Hidden.scale
#print axioms Hidden.ray
#print axioms Hidden.threshold
#print axioms Hidden.absorb
#print axioms Hidden.cone
#print axioms Hidden.energy
