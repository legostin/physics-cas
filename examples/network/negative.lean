-- Exact claims about the compiled inequalities over real coefficients.
-- Physical assumptions, the data and construction of the matrix are external.
import PhysicsCAS

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def domain0 (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ) : Prop :=
    (-1 : ℝ) * z6 ≤ (-1 : ℝ) ∧
    (1 : ℝ) * z6 ≤ (1 : ℝ) ∧
    (-1 : ℝ) * z0 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z0 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z1 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z1 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z2 + (1 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z2 + (-1 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z3 + (-2 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z3 + (2 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z4 + (-2 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z4 + (2 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z5 + (1 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z5 + (-1 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z0 + (1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z0 + (-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z7 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z7 ≤ (1 : ℝ)

def claim0 : Prop :=
  ∃ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, domain0 z0 z1 z2 z3 z4 z5 z6 z7 ∧ 0 < z7

private theorem check0 : claim0 := by
  unfold claim0
  refine ⟨(0 : ℝ), (0 : ℝ), (1 : ℝ), (-2 : ℝ), (-2 : ℝ), (1 : ℝ), (1 : ℝ), (1 : ℝ), ?_⟩
  norm_num [domain0]

def domain2 (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ) : Prop :=
    (-1 : ℝ) * z6 ≤ (-1 : ℝ) ∧
    (1 : ℝ) * z6 ≤ (1 : ℝ) ∧
    (-1 : ℝ) * z0 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z0 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z1 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z1 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z2 + (1 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z2 + (-1 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z3 + (-2 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z3 + (2 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z4 + (-2 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z4 + (2 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z5 + (1 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z5 + (-1 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z0 + (1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z0 + (-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (2 : ℝ) * z0 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (-2 : ℝ) * z0 + (1 : ℝ) * z2 + (1 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (2 : ℝ) * z1 + (-1 : ℝ) * z3 + (-1 : ℝ) * z5 ≤ (0 : ℝ) ∧
    (-2 : ℝ) * z1 + (1 : ℝ) * z3 + (1 : ℝ) * z5 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z0 + (-1 : ℝ) * z1 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z0 + (1 : ℝ) * z1 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z7 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z7 ≤ (1 : ℝ)

def claim1 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, domain2 z0 z1 z2 z3 z4 z5 z6 z7 → (0 : ℝ) ≤ (-1 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 z2 z3 z4 z5 z6 z7 h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
  linear_combination (1 : ℝ) * h0 + (1/2 : ℝ) * h7 + (1/2 : ℝ) * h9 + (1/2 : ℝ) * h11 + (1/2 : ℝ) * h13 + (1/2 : ℝ) * h16 + (1/2 : ℝ) * h18 + (1 : ℝ) * h20

def domain4 (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ) : Prop :=
    (-1 : ℝ) * z6 ≤ (-1 : ℝ) ∧
    (1 : ℝ) * z6 ≤ (1 : ℝ) ∧
    (-1 : ℝ) * z0 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z0 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z1 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z1 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z2 + (1 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z2 + (-1 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z3 + (-2 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z3 + (2 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z4 + (-2 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z4 + (2 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z5 + (1 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z5 + (-1 : ℝ) * z6 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z0 + (1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z0 + (-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z7 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z7 ≤ (1 : ℝ) ∧
    (2 : ℝ) * z0 + (2 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4 + (-1 : ℝ) * z5 + (1 : ℝ) * z7 ≤ (0 : ℝ)

def claim2 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, domain4 z0 z1 z2 z3 z4 z5 z6 z7 → (0 : ℝ) ≤ (-1 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 z1 z2 z3 z4 z5 z6 z7 h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h2 + (1 : ℝ) * h4 + (1/2 : ℝ) * h7 + (1/2 : ℝ) * h9 + (1/2 : ℝ) * h11 + (1/2 : ℝ) * h13 + (1/2 : ℝ) * h16 + (1/2 : ℝ) * h18

theorem constraints : claim0 ∧ claim1 ∧ claim2 :=
  ⟨check0, check1, check2⟩

end Generated
#print axioms Generated.constraints
