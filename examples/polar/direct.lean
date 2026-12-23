-- Rational witnesses for the compiled response problem. The reduction is external.
import PhysicsCAS.Polar

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (0 : ℝ) ≤ (3 : ℝ) * z0 * z0 + (2 : ℝ) * z0 * z1 + (2 : ℝ) * z0 * z3 + (1 : ℝ) * z1 * z1 + (-2 : ℝ) * z1 * z2 + (3 : ℝ) * z2 * z2 + (2 : ℝ) * z2 * z3 + (1 : ℝ) * z3 * z3

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 z3
  apply sub_nonneg.mp
  rw [show ((3 : ℝ) * z0 * z0 + (2 : ℝ) * z0 * z1 + (2 : ℝ) * z0 * z3 + (1 : ℝ) * z1 * z1 + (-2 : ℝ) * z1 * z2 + (3 : ℝ) * z2 * z2 + (2 : ℝ) * z2 * z3 + (1 : ℝ) * z3 * z3) - ((0 : ℝ)) = (3 : ℝ) * ((1 : ℝ) * z0 + (1/3 : ℝ) * z1 + (1/3 : ℝ) * z3)^2 + (2/3 : ℝ) * ((1 : ℝ) * z1 + (-3/2 : ℝ) * z2 + (-1/2 : ℝ) * z3)^2 + (3/2 : ℝ) * ((1 : ℝ) * z2 + (1/3 : ℝ) * z3)^2 + (1/3 : ℝ) * ((1 : ℝ) * z3)^2 by ring]
  positivity

def claim1 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (0 : ℝ) ≤ (6 : ℝ) * z0 * z0 + (4 : ℝ) * z0 * z1 + (4 : ℝ) * z0 * z3 + (1 : ℝ) * z1 * z1 + (4/3 : ℝ) * z1 * z3 + (1 : ℝ) * z3 * z3

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 z2 z3
  apply sub_nonneg.mp
  rw [show ((6 : ℝ) * z0 * z0 + (4 : ℝ) * z0 * z1 + (4 : ℝ) * z0 * z3 + (1 : ℝ) * z1 * z1 + (4/3 : ℝ) * z1 * z3 + (1 : ℝ) * z3 * z3) - ((0 : ℝ)) = (6 : ℝ) * ((1 : ℝ) * z0 + (1/3 : ℝ) * z1 + (1/3 : ℝ) * z3)^2 + (1/3 : ℝ) * ((1 : ℝ) * z1)^2 + (1/3 : ℝ) * ((1 : ℝ) * z3)^2 by ring]
  positivity

def claim2 : Prop :=
  (0 : ℝ) = (0 : ℝ) ∧
    (-1 : ℝ) * (-1 : ℝ) = (-1 : ℝ) * (-1 : ℝ) ∧
    (-3 : ℝ) * (1 : ℝ) = (3 : ℝ) * (-1 : ℝ) ∧
    (-1 : ℝ) * (1 : ℝ) = (1 : ℝ) * (-1 : ℝ) ∧
    (-2/3 : ℝ) * (-1 : ℝ) = (-2/3 : ℝ) * (-1 : ℝ) ∧
    (-1 : ℝ) * (1 : ℝ) = (1 : ℝ) * (-1 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (-1 : ℝ) * (1 : ℝ) = (-1 : ℝ) * (1 : ℝ) ∧
    (-2/3 : ℝ) * (1 : ℝ) = (-2/3 : ℝ) * (1 : ℝ) ∧
    (-3 : ℝ) * (1 : ℝ) = (-3 : ℝ) ∧
    (-1 : ℝ) * (1 : ℝ) = (-1 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (-1 : ℝ) * (1 : ℝ) = (-1 : ℝ) ∧
    (1 : ℝ) * (-3 : ℝ) = (-3 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (0 : ℝ) ≤ (1 : ℝ) * z1 * z1 + (-4 : ℝ) * z1 * z2 + (-4/3 : ℝ) * z1 * z3 + (6 : ℝ) * z2 * z2 + (4 : ℝ) * z2 * z3 + (1 : ℝ) * z3 * z3

private theorem check3 : claim3 := by
  unfold claim3
  intro z0 z1 z2 z3
  apply sub_nonneg.mp
  rw [show ((1 : ℝ) * z1 * z1 + (-4 : ℝ) * z1 * z2 + (-4/3 : ℝ) * z1 * z3 + (6 : ℝ) * z2 * z2 + (4 : ℝ) * z2 * z3 + (1 : ℝ) * z3 * z3) - ((0 : ℝ)) = (1 : ℝ) * ((1 : ℝ) * z1 + (-2 : ℝ) * z2 + (-2/3 : ℝ) * z3)^2 + (2 : ℝ) * ((1 : ℝ) * z2 + (1/3 : ℝ) * z3)^2 + (1/3 : ℝ) * ((1 : ℝ) * z3)^2 by ring]
  positivity

def claim4 : Prop :=
  (0 : ℝ) = (0 : ℝ) ∧
    (1 : ℝ) * (-1 : ℝ) = (1 : ℝ) * (-1 : ℝ) ∧
    (3 : ℝ) * (1 : ℝ) = (-3 : ℝ) * (-1 : ℝ) ∧
    (1 : ℝ) * (1 : ℝ) = (-1 : ℝ) * (-1 : ℝ) ∧
    (2/3 : ℝ) * (-1 : ℝ) = (2/3 : ℝ) * (-1 : ℝ) ∧
    (1 : ℝ) * (1 : ℝ) = (-1 : ℝ) * (-1 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (1 : ℝ) * (1 : ℝ) = (1 : ℝ) * (1 : ℝ) ∧
    (2/3 : ℝ) * (1 : ℝ) = (2/3 : ℝ) * (1 : ℝ) ∧
    (3 : ℝ) * (1 : ℝ) = (3 : ℝ) ∧
    (1 : ℝ) * (1 : ℝ) = (1 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (1 : ℝ) * (1 : ℝ) = (1 : ℝ) ∧
    (1 : ℝ) * (3 : ℝ) = (3 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 ∧ claim4 :=
  ⟨check0, check1, check2, check3, check4⟩

end Generated
#print axioms Generated.constraints
#print axioms Polar.ellipsoid
#print axioms Polar.endpoint
#print axioms Polar.minimax
#print axioms Polar.circle
#print axioms Polar.spectrum
