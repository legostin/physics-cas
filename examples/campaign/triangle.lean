-- Compiled rational systems, separating bounds and feasible points.
-- Enumeration, input conversion and the physical model are external.
import PhysicsCAS.Campaign

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (-1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  (0 : ℝ) ≤ (0 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  (3 : ℝ) * (1 : ℝ) + (-3 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  (-3 : ℝ) * (1 : ℝ) + (3 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  (-1 : ℝ) * (1/2 : ℝ) ≤ (0 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (1 : ℝ) * (1/2 : ℝ) + (1 : ℝ) * (1/2 : ℝ) ≤ (1 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (-1 : ℝ) * (1/2 : ℝ) + (-1 : ℝ) * (1/2 : ℝ) ≤ (-1 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  (-1 : ℝ) * (3/2 : ℝ) ≤ (0 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (3 : ℝ) * (1/2 : ℝ) + (-1 : ℝ) * (3/2 : ℝ) ≤ (0 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  (-3 : ℝ) * (1/2 : ℝ) + (-1 : ℝ) * (3/2 : ℝ) ≤ (0 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 : ℝ, (-1 : ℝ) * z0 + (-1 : ℝ) * z1 ≤ (-1 : ℝ) →
  (3 : ℝ) * z0 + (-1 : ℝ) * z6 ≤ (0 : ℝ) →
  (3 : ℝ) * z1 + (-1 : ℝ) * z6 ≤ (0 : ℝ) →
  (-1 : ℝ) * z6 ≤ (-3/2 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  intro z0 z1 z2 z3 z4 z5 z6 h0 h1 h2
  linear_combination (3/2 : ℝ) * h0 + (1/2 : ℝ) * h1 + (1/2 : ℝ) * h2

theorem constraints : (((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ ((claim9 ∧ claim10) ∧ (claim11 ∧ claim12)))) :=
  ⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨⟨check9, check10⟩, ⟨check11, check12⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Campaign.completion
#print axioms Campaign.intervals
#print axioms Campaign.error
#print axioms Campaign.separate
#print axioms Campaign.star
