-- Exact claims about the compiled inequalities over real coefficients.
-- Physical assumptions, the data and construction of the matrix are external.
import PhysicsCAS

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1 : ℝ) * z1 + (1 : ℝ) * z5 = 0 → (-1 : ℝ) * z1 + (1 : ℝ) * z3 = 0 → (-1 : ℝ) * z0 + (1 : ℝ) * z4 = 0 → (3 : ℝ) * z0 + (9 : ℝ) * z1 = 0 → (1 : ℝ) * z3 + (1 : ℝ) * z4 + (2 : ℝ) * z5 = 0

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2 h4
  linear_combination (2 : ℝ) * h0 + (1 : ℝ) * h1 + (1 : ℝ) * h2 + (1/3 : ℝ) * h4

def claim1 : Prop :=
  (6 : ℝ) * ((0 : ℝ))^1 + (-3 : ℝ) * ((0 : ℝ))^1 + (-3 : ℝ) * ((0 : ℝ))^1 = 0 ∧
  (3 : ℝ) * ((0 : ℝ))^1 + (9 : ℝ) * ((0 : ℝ))^1 = 0 ∧
  (54 : ℝ) * ((0 : ℝ))^1 + (18 : ℝ) * ((0 : ℝ))^1 + (-36 : ℝ) * ((0 : ℝ))^1 + (-108 : ℝ) * ((0 : ℝ))^1 + (-144 : ℝ) * ((0 : ℝ))^1 = 0 ∧
  (6 : ℝ) * ((0 : ℝ))^1 + (18 : ℝ) * ((0 : ℝ))^1 + (-1 : ℝ) * ((0 : ℝ))^1 + (-9 : ℝ) * ((0 : ℝ))^1 + (-3 : ℝ) * ((0 : ℝ))^1 + (-9 : ℝ) * ((0 : ℝ))^1 = 0 ∧
  (-18 : ℝ) * ((0 : ℝ))^2 + (18 : ℝ) * ((0 : ℝ))^2 + (18 : ℝ) * ((0 : ℝ))^2 + (18 : ℝ) * ((0 : ℝ))^2 + (-36 : ℝ) * ((0 : ℝ))^2 = 0 ∧
  (6 : ℝ) * ((0 : ℝ))^3 + (18 : ℝ) * ((0 : ℝ))^3 + (-1 : ℝ) * ((0 : ℝ))^3 + (-9 : ℝ) * ((0 : ℝ))^3 + (-3 : ℝ) * ((0 : ℝ))^3 + (-9 : ℝ) * ((0 : ℝ))^3 = 0 ∧
  (-1 : ℝ) * ((0 : ℝ))^1 + (1 : ℝ) * ((0 : ℝ))^1 = 0 ∧
  (-1 : ℝ) * ((0 : ℝ))^1 + (1 : ℝ) * ((0 : ℝ))^1 = 0 ∧
  (-1 : ℝ) * ((0 : ℝ))^1 + (1 : ℝ) * ((0 : ℝ))^1 = 0 ∧
  (1 : ℝ) * ((0 : ℝ))^1 + (1 : ℝ) * ((0 : ℝ))^1 + (2 : ℝ) * ((0 : ℝ))^1 = (0 : ℝ) ∧
  (2 : ℝ) * ((0 : ℝ))^1 + (1 : ℝ) * ((0 : ℝ))^1 = (0 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

theorem constraints : claim0 ∧ claim1 :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
