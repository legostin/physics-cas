-- Rational witnesses for the compiled response problem. The reduction is external.
import PhysicsCAS.Polar

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (0 : ℝ) ≤ (9/40 : ℝ) * z1 * z1 + (9/40 : ℝ) * z3 * z3

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 z3
  apply sub_nonneg.mp
  rw [show ((9/40 : ℝ) * z1 * z1 + (9/40 : ℝ) * z3 * z3) - ((0 : ℝ)) = (9/40 : ℝ) * ((1 : ℝ) * z1)^2 + (9/40 : ℝ) * ((1 : ℝ) * z3)^2 by ring]
  positivity

def claim1 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (0 : ℝ) ≤ (45/64 : ℝ) * z0 * z0 + (9/20 : ℝ) * z1 * z1 + (9/20 : ℝ) * z2 * z2

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 z2 z3
  apply sub_nonneg.mp
  rw [show ((45/64 : ℝ) * z0 * z0 + (9/20 : ℝ) * z1 * z1 + (9/20 : ℝ) * z2 * z2) - ((0 : ℝ)) = (45/64 : ℝ) * ((1 : ℝ) * z0)^2 + (9/20 : ℝ) * ((1 : ℝ) * z1)^2 + (9/20 : ℝ) * ((1 : ℝ) * z2)^2 by ring]
  positivity

def claim2 : Prop :=
  (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (5/4 : ℝ) * (1 : ℝ) = (-5/4 : ℝ) * (-1 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (5/4 : ℝ) * (3/5 : ℝ) = (3/4 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (4/5 : ℝ) * (1 : ℝ) = (-4/5 : ℝ) * (-1 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (4/5 : ℝ) * (1 : ℝ) = (4/5 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (1 : ℝ) * (4/5 : ℝ) = (4/5 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (0 : ℝ) ≤ (45/64 : ℝ) * z0 * z0 + (9/20 : ℝ) * z2 * z2 + (9/20 : ℝ) * z3 * z3

private theorem check3 : claim3 := by
  unfold claim3
  intro z0 z1 z2 z3
  apply sub_nonneg.mp
  rw [show ((45/64 : ℝ) * z0 * z0 + (9/20 : ℝ) * z2 * z2 + (9/20 : ℝ) * z3 * z3) - ((0 : ℝ)) = (45/64 : ℝ) * ((1 : ℝ) * z0)^2 + (9/20 : ℝ) * ((1 : ℝ) * z2)^2 + (9/20 : ℝ) * ((1 : ℝ) * z3)^2 by ring]
  positivity

def claim4 : Prop :=
  (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (5/4 : ℝ) * (1 : ℝ) = (-5/4 : ℝ) * (-1 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (5/4 : ℝ) * (3/5 : ℝ) = (3/4 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (5/4 : ℝ) * (1 : ℝ) = (-5/4 : ℝ) * (-1 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (5/4 : ℝ) * (1 : ℝ) = (5/4 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (1 : ℝ) * (5/4 : ℝ) = (5/4 : ℝ)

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
