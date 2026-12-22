-- Rational projections, interval and polynomial certificates.
-- Compilation of the observations and model classes is external.
import PhysicsCAS.Probes

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 : ℝ, (1/2 : ℝ) * z0 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 ≤ (-1 : ℝ) →
  (0 : ℝ) ≤ (-1 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 h0 h1
  linear_combination (2 : ℝ) * h0 + (1 : ℝ) * h1

def claim1 : Prop :=
  (1/2 : ℝ) ≤ (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) / ((1 : ℝ) + (1 : ℝ)) + (1 : ℝ) * (1 : ℝ) * (0 : ℝ) * (0 : ℝ) / ((1 : ℝ) + (1 : ℝ)) ∧
  (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) / ((1 : ℝ) + (1 : ℝ)) + (1 : ℝ) * (1 : ℝ) * (0 : ℝ) * (0 : ℝ) / ((1 : ℝ) + (1 : ℝ)) ≤ (1/2 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  (1/3 : ℝ) ≤ (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) / ((2 : ℝ) + (1 : ℝ)) + (1 : ℝ) * (1 : ℝ) * (0 : ℝ) * (0 : ℝ) / ((2 : ℝ) + (1 : ℝ)) ∧
  (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) / ((2 : ℝ) + (1 : ℝ)) + (1 : ℝ) * (1 : ℝ) * (0 : ℝ) * (0 : ℝ) / ((2 : ℝ) + (1 : ℝ)) ≤ (1/3 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  (1/4 : ℝ) ≤ (1 : ℝ) * (1 : ℝ) * (0 : ℝ) * (0 : ℝ) / ((3 : ℝ) + (1 : ℝ)) + (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) / ((3 : ℝ) + (1 : ℝ)) ∧
  (1 : ℝ) * (1 : ℝ) * (0 : ℝ) * (0 : ℝ) / ((3 : ℝ) + (1 : ℝ)) + (1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) / ((3 : ℝ) + (1 : ℝ)) ≤ (1/4 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, (-1/2 : ℝ) * z0 + (-1/2 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (1/3 : ℝ) * z0 + (2/3 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (-1 : ℝ) * z1 ≤ (-1 : ℝ) →
  (-1 : ℝ) * z0 ≤ (-1/2 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro z0 z1 z2 z3 z4 h0 h1 h2
  linear_combination (3 : ℝ) * h0 + (3 : ℝ) * h1 + (1/2 : ℝ) * h2

def claim5 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, (1/2 : ℝ) * z0 + (1/2 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1/3 : ℝ) * z0 + (-2/3 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (1 : ℝ) * z0 + (1 : ℝ) * z1 ≤ (1 : ℝ) →
  (1 : ℝ) * z0 ≤ (1/2 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  intro z0 z1 z2 z3 z4 h0 h1 h2
  linear_combination (3 : ℝ) * h0 + (3 : ℝ) * h1 + (1/2 : ℝ) * h2

def claim6 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, (1/2 : ℝ) * z0 + (1/2 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1/3 : ℝ) * z0 + (-2/3 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (-1 : ℝ) * z1 ≤ (-1 : ℝ) →
  (-1 : ℝ) * z1 ≤ (-1/2 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  intro z0 z1 z2 z3 z4 h0 h1 h2
  linear_combination (3 : ℝ) * h0 + (3 : ℝ) * h1 + (1/2 : ℝ) * h2

def claim7 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, (-1/2 : ℝ) * z0 + (-1/2 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (1/3 : ℝ) * z0 + (2/3 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (1 : ℝ) * z0 + (1 : ℝ) * z1 ≤ (1 : ℝ) →
  (1 : ℝ) * z1 ≤ (1/2 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  intro z0 z1 z2 z3 z4 h0 h1 h2
  linear_combination (3 : ℝ) * h0 + (3 : ℝ) * h1 + (1/2 : ℝ) * h2

def claim8 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, (-1/2 : ℝ) * z0 + (-1/2 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (1/3 : ℝ) * z0 + (2/3 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (-4 : ℝ) * z1 ≤ (-1 : ℝ) →
  (-1 : ℝ) * z2 ≤ (-1/5 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  intro z0 z1 z2 z3 z4 h0 h1 h2
  linear_combination (4/5 : ℝ) * h0 + (9/5 : ℝ) * h1 + (1/5 : ℝ) * h2

def claim9 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, (1/2 : ℝ) * z0 + (1/2 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1/3 : ℝ) * z0 + (-2/3 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (1 : ℝ) * z0 + (4 : ℝ) * z1 ≤ (1 : ℝ) →
  (1 : ℝ) * z2 ≤ (1/5 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  intro z0 z1 z2 z3 z4 h0 h1 h2
  linear_combination (4/5 : ℝ) * h0 + (9/5 : ℝ) * h1 + (1/5 : ℝ) * h2

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 ∧ claim4 ∧ claim5 ∧ claim6 ∧ claim7 ∧ claim8 ∧ claim9 :=
  ⟨check0, check1, check2, check3, check4, check5, check6, check7, check8, check9⟩

end Generated
#print axioms Generated.constraints
