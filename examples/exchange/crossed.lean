-- Exact claims about the compiled inequalities over real coefficients.
-- Physical assumptions, the data and construction of the matrix are external.
import PhysicsCAS

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def domain0 (z0 z1 : ℝ) : Prop :=
    (-1 : ℝ) * z0 ≤ (-3/5 : ℝ) ∧
    (1 : ℝ) * z0 ≤ (7/5 : ℝ) ∧
    (-1 : ℝ) * z1 ≤ (2/5 : ℝ) ∧
    (1 : ℝ) * z1 ≤ (2/5 : ℝ)

def claim0 : Prop :=
  ∃ z0 z1 : ℝ, domain0 z0 z1

private theorem check0 : claim0 := by
  unfold claim0
  refine ⟨(3/5 : ℝ), (-2/5 : ℝ), ?_⟩
  norm_num [domain0]

def domain2 (z0 z1 : ℝ) : Prop :=
    (-1 : ℝ) * z0 ≤ (2/5 : ℝ) ∧
    (1 : ℝ) * z0 ≤ (2/5 : ℝ) ∧
    (-1 : ℝ) * z1 ≤ (-3/5 : ℝ) ∧
    (1 : ℝ) * z1 ≤ (7/5 : ℝ)

def claim1 : Prop :=
  ∃ z0 z1 : ℝ, domain2 z0 z1

private theorem check1 : claim1 := by
  unfold claim1
  refine ⟨(-2/5 : ℝ), (3/5 : ℝ), ?_⟩
  norm_num [domain2]

def claim2 : Prop :=
  ∀ a b z0 z1 : ℝ, (1 : ℝ) * (a * ((1 : ℝ) * z0)) * (b * ((1 : ℝ) * z1)) + (-1 : ℝ) * (a * ((1 : ℝ) * z1)) * (b * ((1 : ℝ) * z0)) = 0

private theorem check2 : claim2 := by
  unfold claim2
  intro a b z0 z1
  ring

def domain5 (z0 z1 z2 z3 : ℝ) : Prop :=
    (-1 : ℝ) * z0 + (3/5 : ℝ) * z2 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z0 + (-7/5 : ℝ) * z2 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z1 + (-2/5 : ℝ) * z2 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z1 + (-2/5 : ℝ) * z2 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z0 + (-2/5 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z0 + (-2/5 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z1 + (3/5 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z1 + (-7/5 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z2 ≤ (-1 : ℝ) ∧
    (-1 : ℝ) * z3 ≤ (-1 : ℝ)

def claim3 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, domain5 z0 z1 z2 z3 → (0 : ℝ) ≤ (-1 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro z0 z1 z2 z3 h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  linear_combination (3 : ℝ) * h0 + (2 : ℝ) * h3 + (3 : ℝ) * h5 + (2 : ℝ) * h6 + (1 : ℝ) * h8

def domain7 (z0 z1 z2 z3 : ℝ) : Prop :=
    (-1 : ℝ) * z0 + (3/5 : ℝ) * z2 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z0 + (-7/5 : ℝ) * z2 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z1 + (-2/5 : ℝ) * z2 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z1 + (-2/5 : ℝ) * z2 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z0 + (-2/5 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z0 + (-2/5 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z1 + (3/5 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z1 + (-7/5 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z2 ≤ (-1 : ℝ) ∧
    (-1 : ℝ) * z3 ≤ (-1 : ℝ)

def claim4 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, domain7 z0 z1 z2 z3 → (0 : ℝ) ≤ (-1 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro z0 z1 z2 z3 h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  linear_combination (3 : ℝ) * h0 + (2 : ℝ) * h2 + (3 : ℝ) * h4 + (2 : ℝ) * h6 + (1 : ℝ) * h8

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 ∧ claim4 :=
  ⟨check0, check1, check2, check3, check4⟩

end Generated
#print axioms Generated.constraints
