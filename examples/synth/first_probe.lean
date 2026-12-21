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
    (-1 : ℝ) * z0 + (-1 : ℝ) * z2 + (1 : ℝ) * z5 ≤ (-3 : ℝ)

def claim0 : Prop :=
  ∀ t : ℝ, ∃ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 ∧ (1 : ℝ) * z0 = t

private theorem check0 : claim0 := by
  unfold claim0
  intro t
  refine ⟨(5 : ℝ) + (t - (5 : ℝ)) * (1 : ℝ), (-1 : ℝ) + (t - (5 : ℝ)) * (-1 : ℝ), (-2 : ℝ) + (t - (5 : ℝ)) * (-1 : ℝ), (0 : ℝ) + (t - (5 : ℝ)) * (1 : ℝ), (0 : ℝ) + (t - (5 : ℝ)) * (0 : ℝ), (0 : ℝ) + (t - (5 : ℝ)) * (0 : ℝ), ?_⟩
  unfold domain0
  ring_nf
  norm_num

def claim1 : Prop :=
  ∀ t : ℝ, ∃ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 ∧ (1 : ℝ) * z1 = t

private theorem check1 : claim1 := by
  unfold claim1
  intro t
  refine ⟨(5 : ℝ) + (t - (-1 : ℝ)) * (-1 : ℝ), (-1 : ℝ) + (t - (-1 : ℝ)) * (1 : ℝ), (-2 : ℝ) + (t - (-1 : ℝ)) * (1 : ℝ), (0 : ℝ) + (t - (-1 : ℝ)) * (-1 : ℝ), (0 : ℝ) + (t - (-1 : ℝ)) * (0 : ℝ), (0 : ℝ) + (t - (-1 : ℝ)) * (0 : ℝ), ?_⟩
  unfold domain0
  ring_nf
  norm_num

def claim2 : Prop :=
  ∀ t : ℝ, ∃ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 ∧ (1 : ℝ) * z2 = t

private theorem check2 : claim2 := by
  unfold claim2
  intro t
  refine ⟨(5 : ℝ) + (t - (-2 : ℝ)) * (-1 : ℝ), (-1 : ℝ) + (t - (-2 : ℝ)) * (1 : ℝ), (-2 : ℝ) + (t - (-2 : ℝ)) * (1 : ℝ), (0 : ℝ) + (t - (-2 : ℝ)) * (-1 : ℝ), (0 : ℝ) + (t - (-2 : ℝ)) * (0 : ℝ), (0 : ℝ) + (t - (-2 : ℝ)) * (0 : ℝ), ?_⟩
  unfold domain0
  ring_nf
  norm_num

def claim3 : Prop :=
  ∀ t : ℝ, ∃ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 ∧ (1 : ℝ) * z3 = t

private theorem check3 : claim3 := by
  unfold claim3
  intro t
  refine ⟨(5 : ℝ) + (t - (0 : ℝ)) * (1 : ℝ), (-1 : ℝ) + (t - (0 : ℝ)) * (-1 : ℝ), (-2 : ℝ) + (t - (0 : ℝ)) * (-1 : ℝ), (0 : ℝ) + (t - (0 : ℝ)) * (1 : ℝ), (0 : ℝ) + (t - (0 : ℝ)) * (0 : ℝ), (0 : ℝ) + (t - (0 : ℝ)) * (0 : ℝ), ?_⟩
  unfold domain0
  ring_nf
  norm_num

def claim4 : Prop :=
  (∀ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 → (-1 : ℝ) * z4 ≤ (0 : ℝ)) ∧
  (∃ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 ∧ (-1 : ℝ) * z4 = (0 : ℝ))

private theorem check4 : claim4 := by
  unfold claim4
  constructor
  · intro z0 z1 z2 z3 z4 z5 h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    linear_combination (1 : ℝ) * h3
  · refine ⟨(5 : ℝ), (-1 : ℝ), (-2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ?_⟩
    norm_num [domain0]

def claim5 : Prop :=
  (∀ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 → (1 : ℝ) * z4 ≤ (0 : ℝ)) ∧
  (∃ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 ∧ (1 : ℝ) * z4 = (0 : ℝ))

private theorem check5 : claim5 := by
  unfold claim5
  constructor
  · intro z0 z1 z2 z3 z4 z5 h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    linear_combination (1 : ℝ) * h2
  · refine ⟨(5 : ℝ), (-1 : ℝ), (-2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ?_⟩
    norm_num [domain0]

def claim6 : Prop :=
  (∀ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 → (-1 : ℝ) * z5 ≤ (0 : ℝ)) ∧
  (∃ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 ∧ (-1 : ℝ) * z5 = (0 : ℝ))

private theorem check6 : claim6 := by
  unfold claim6
  constructor
  · intro z0 z1 z2 z3 z4 z5 h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    linear_combination (1 : ℝ) * h1
  · refine ⟨(5 : ℝ), (-1 : ℝ), (-2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ?_⟩
    norm_num [domain0]

def claim7 : Prop :=
  (∀ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 → (1 : ℝ) * z5 ≤ (0 : ℝ)) ∧
  (∃ z0 z1 z2 z3 z4 z5 : ℝ, domain0 z0 z1 z2 z3 z4 z5 ∧ (1 : ℝ) * z5 = (0 : ℝ))

private theorem check7 : claim7 := by
  unfold claim7
  constructor
  · intro z0 z1 z2 z3 z4 z5 h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    linear_combination (1 : ℝ) * h0
  · refine ⟨(5 : ℝ), (-1 : ℝ), (-2 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ?_⟩
    norm_num [domain0]

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 ∧ claim4 ∧ claim5 ∧ claim6 ∧ claim7 :=
  ⟨check0, check1, check2, check3, check4, check5, check6, check7⟩

end Generated
#print axioms Generated.constraints
