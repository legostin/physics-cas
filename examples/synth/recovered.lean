-- Exact claims about the compiled inequalities over real coefficients.
-- Physical assumptions, the data and construction of the matrix are external.
import PhysicsCAS

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def domain0 (z0 z1 z2 z3 z4 z5 : ℝ) : Prop :=
    (1 : ℝ) * z5 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z5 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z5 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z5 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z0 + (1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z3 + (-1 : ℝ) * z5 ≤ (2 : ℝ) ∧
    (-1 : ℝ) * z0 + (-1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z3 + (1 : ℝ) * z5 ≤ (-2 : ℝ) ∧
    (1/4 : ℝ) * z0 + (1/4 : ℝ) * z1 + (1/8 : ℝ) * z2 + (1/8 : ℝ) * z3 + (-1 : ℝ) * z5 ≤ (3/4 : ℝ) ∧
    (-1/4 : ℝ) * z0 + (-1/4 : ℝ) * z1 + (-1/8 : ℝ) * z2 + (-1/8 : ℝ) * z3 + (1 : ℝ) * z5 ≤ (-3/4 : ℝ) ∧
    (1 : ℝ) * z0 + (1 : ℝ) * z2 + (-1 : ℝ) * z5 ≤ (3 : ℝ) ∧
    (-1 : ℝ) * z0 + (-1 : ℝ) * z2 + (1 : ℝ) * z5 ≤ (-3 : ℝ) ∧
    (1/4 : ℝ) * z0 + (1/8 : ℝ) * z2 + (-1 : ℝ) * z5 ≤ (1 : ℝ) ∧
    (-1/4 : ℝ) * z0 + (-1/8 : ℝ) * z2 + (1 : ℝ) * z5 ≤ (-1 : ℝ)

def claim0 : Prop :=
  (∀ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 → (-1 : ℝ) * z0 ≤ (-5 : ℝ)) ∧
  (∃ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 ∧ (-1 : ℝ) * z0 = (-5 : ℝ))

private theorem check0 : claim0 := by
  unfold claim0
  constructor
  · intro z0 z1 z2 z3 z4 z5 h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    linear_combination (7 : ℝ) * h1 + (1 : ℝ) * h12 + (8 : ℝ) * h15
  · refine ⟨(5 : ℝ), (-1 : ℝ), (-2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ?_⟩
    norm_num [domain0]

def claim1 : Prop :=
  (∀ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 → (1 : ℝ) * z0 ≤ (5 : ℝ)) ∧
  (∃ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 ∧ (1 : ℝ) * z0 = (5 : ℝ))

private theorem check1 : claim1 := by
  unfold claim1
  constructor
  · intro z0 z1 z2 z3 z4 z5 h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    linear_combination (7 : ℝ) * h0 + (1 : ℝ) * h13 + (8 : ℝ) * h14
  · refine ⟨(5 : ℝ), (-1 : ℝ), (-2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ?_⟩
    norm_num [domain0]

def claim2 : Prop :=
  (∀ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 → (-1 : ℝ) * z1 ≤ (1 : ℝ)) ∧
  (∃ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 ∧ (-1 : ℝ) * z1 = (1 : ℝ))

private theorem check2 : claim2 := by
  unfold claim2
  constructor
  · intro z0 z1 z2 z3 z4 z5 h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    linear_combination (1 : ℝ) * h8 + (8 : ℝ) * h11 + (1 : ℝ) * h13 + (8 : ℝ) * h14
  · refine ⟨(5 : ℝ), (-1 : ℝ), (-2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ?_⟩
    norm_num [domain0]

def claim3 : Prop :=
  (∀ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 → (1 : ℝ) * z1 ≤ (-1 : ℝ)) ∧
  (∃ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 ∧ (1 : ℝ) * z1 = (-1 : ℝ))

private theorem check3 : claim3 := by
  unfold claim3
  constructor
  · intro z0 z1 z2 z3 z4 z5 h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    linear_combination (1 : ℝ) * h9 + (8 : ℝ) * h10 + (1 : ℝ) * h12 + (8 : ℝ) * h15
  · refine ⟨(5 : ℝ), (-1 : ℝ), (-2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ?_⟩
    norm_num [domain0]

def claim4 : Prop :=
  (∀ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 → (-1 : ℝ) * z2 ≤ (2 : ℝ)) ∧
  (∃ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 ∧ (-1 : ℝ) * z2 = (2 : ℝ))

private theorem check4 : claim4 := by
  unfold claim4
  constructor
  · intro z0 z1 z2 z3 z4 z5 h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    linear_combination (6 : ℝ) * h0 + (2 : ℝ) * h13 + (8 : ℝ) * h14
  · refine ⟨(5 : ℝ), (-1 : ℝ), (-2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ?_⟩
    norm_num [domain0]

def claim5 : Prop :=
  (∀ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 → (1 : ℝ) * z2 ≤ (-2 : ℝ)) ∧
  (∃ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 ∧ (1 : ℝ) * z2 = (-2 : ℝ))

private theorem check5 : claim5 := by
  unfold claim5
  constructor
  · intro z0 z1 z2 z3 z4 z5 h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    linear_combination (6 : ℝ) * h1 + (2 : ℝ) * h12 + (8 : ℝ) * h15
  · refine ⟨(5 : ℝ), (-1 : ℝ), (-2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ?_⟩
    norm_num [domain0]

def claim6 : Prop :=
  (∀ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 → (-1 : ℝ) * z3 ≤ (0 : ℝ)) ∧
  (∃ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 ∧ (-1 : ℝ) * z3 = (0 : ℝ))

private theorem check6 : claim6 := by
  unfold claim6
  constructor
  · intro z0 z1 z2 z3 z4 z5 h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    linear_combination (2 : ℝ) * h9 + (8 : ℝ) * h10 + (2 : ℝ) * h12 + (8 : ℝ) * h15
  · refine ⟨(5 : ℝ), (-1 : ℝ), (-2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ?_⟩
    norm_num [domain0]

def claim7 : Prop :=
  (∀ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 → (1 : ℝ) * z3 ≤ (0 : ℝ)) ∧
  (∃ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 ∧ (1 : ℝ) * z3 = (0 : ℝ))

private theorem check7 : claim7 := by
  unfold claim7
  constructor
  · intro z0 z1 z2 z3 z4 z5 h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    linear_combination (2 : ℝ) * h8 + (8 : ℝ) * h11 + (2 : ℝ) * h13 + (8 : ℝ) * h14
  · refine ⟨(5 : ℝ), (-1 : ℝ), (-2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ?_⟩
    norm_num [domain0]

def claim8 : Prop :=
  (∀ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 → (-1 : ℝ) * z4 ≤ (0 : ℝ)) ∧
  (∃ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 ∧ (-1 : ℝ) * z4 = (0 : ℝ))

private theorem check8 : claim8 := by
  unfold claim8
  constructor
  · intro z0 z1 z2 z3 z4 z5 h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    linear_combination (1 : ℝ) * h3
  · refine ⟨(5 : ℝ), (-1 : ℝ), (-2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ?_⟩
    norm_num [domain0]

def claim9 : Prop :=
  (∀ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 → (1 : ℝ) * z4 ≤ (0 : ℝ)) ∧
  (∃ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 ∧ (1 : ℝ) * z4 = (0 : ℝ))

private theorem check9 : claim9 := by
  unfold claim9
  constructor
  · intro z0 z1 z2 z3 z4 z5 h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    linear_combination (1 : ℝ) * h2
  · refine ⟨(5 : ℝ), (-1 : ℝ), (-2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ?_⟩
    norm_num [domain0]

def claim10 : Prop :=
  (∀ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 → (-1 : ℝ) * z5 ≤ (0 : ℝ)) ∧
  (∃ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 ∧ (-1 : ℝ) * z5 = (0 : ℝ))

private theorem check10 : claim10 := by
  unfold claim10
  constructor
  · intro z0 z1 z2 z3 z4 z5 h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    linear_combination (1 : ℝ) * h1
  · refine ⟨(5 : ℝ), (-1 : ℝ), (-2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ?_⟩
    norm_num [domain0]

def claim11 : Prop :=
  (∀ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 → (1 : ℝ) * z5 ≤ (0 : ℝ)) ∧
  (∃ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 ∧ (1 : ℝ) * z5 = (0 : ℝ))

private theorem check11 : claim11 := by
  unfold claim11
  constructor
  · intro z0 z1 z2 z3 z4 z5 h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    linear_combination (1 : ℝ) * h0
  · refine ⟨(5 : ℝ), (-1 : ℝ), (-2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ?_⟩
    norm_num [domain0]

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 ∧ claim4 ∧ claim5 ∧ claim6 ∧ claim7 ∧ claim8 ∧ claim9 ∧ claim10 ∧ claim11 :=
  ⟨check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11⟩

end Generated
#print axioms Generated.constraints
