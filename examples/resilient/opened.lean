-- Compiled bounds. Branch coverage and numerical enclosures are external.
import PhysicsCAS.Resilient

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (-9/10 : ℝ) < 0

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  ∀ z0 : ℝ, (1 : ℝ) * z0 ≤ (11/10 : ℝ) →
  (-1 : ℝ) * z0 ≤ (-39/10 : ℝ) →
  (0 : ℝ) ≤ (-14/5 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 h0 h1
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h1

def claim2 : Prop :=
  (-14/5 : ℝ) < 0

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  ∀ z0 : ℝ, (-1 : ℝ) * z0 ≤ (-9/10 : ℝ) →
  (1 : ℝ) * z0 ≤ (-499/100 : ℝ) →
  (0 : ℝ) ≤ (-589/100 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro z0 h0 h1
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h1

def claim4 : Prop :=
  (-589/100 : ℝ) < 0

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  ∀ z0 : ℝ, (1 : ℝ) * z0 ≤ (11/10 : ℝ) →
  (-2 : ℝ) * z0 ≤ (-39/10 : ℝ) →
  (0 : ℝ) ≤ (-17/10 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  intro z0 h0 h1
  linear_combination (2 : ℝ) * h0 + (1 : ℝ) * h1

def claim6 : Prop :=
  (-17/10 : ℝ) < 0

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  ∀ z0 : ℝ, (-1 : ℝ) * z0 ≤ (-9/10 : ℝ) →
  (1/2 : ℝ) * z0 ≤ (-499/100 : ℝ) →
  (0 : ℝ) ≤ (-136/25 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  intro z0 h0 h1
  linear_combination (1/2 : ℝ) * h0 + (1 : ℝ) * h1

def claim8 : Prop :=
  (-136/25 : ℝ) < 0

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  ∀ z0 : ℝ, (-1 : ℝ) * z0 ≤ (-9/10 : ℝ) →
  (1/4 : ℝ) * z0 ≤ (-499/100 : ℝ) →
  (0 : ℝ) ≤ (-1043/200 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  intro z0 h0 h1
  linear_combination (1/4 : ℝ) * h0 + (1 : ℝ) * h1

def claim10 : Prop :=
  (-1043/200 : ℝ) < 0

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  ∀ z0 : ℝ, (-1 : ℝ) * z0 ≤ (-9/10 : ℝ) →
  (8 : ℝ) * z0 ≤ (41/10 : ℝ) →
  (0 : ℝ) ≤ (-31/10 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  intro z0 h0 h1
  linear_combination (8 : ℝ) * h0 + (1 : ℝ) * h1

def claim12 : Prop :=
  (-31/10 : ℝ) < 0

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  ∀ z0 : ℝ, (-1 : ℝ) * z0 ≤ (-9/10 : ℝ) →
  (1/8 : ℝ) * z0 ≤ (-499/100 : ℝ) →
  (0 : ℝ) ≤ (-2041/400 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  intro z0 h0 h1
  linear_combination (1/8 : ℝ) * h0 + (1 : ℝ) * h1

def claim14 : Prop :=
  (-2041/400 : ℝ) < 0

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

theorem constraints : (((claim0 ∧ (claim1 ∧ claim2)) ∧ ((claim3 ∧ claim4) ∧ (claim5 ∧ claim6))) ∧ (((claim7 ∧ claim8) ∧ (claim9 ∧ claim10)) ∧ ((claim11 ∧ claim12) ∧ (claim13 ∧ claim14)))) :=
  ⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨⟨check3, check4⟩, ⟨check5, check6⟩⟩⟩, ⟨⟨⟨check7, check8⟩, ⟨check9, check10⟩⟩, ⟨⟨check11, check12⟩, ⟨check13, check14⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Resilient.overlap
#print axioms Resilient.hide
#print axioms Resilient.expose
#print axioms Resilient.branch
#print axioms Resilient.critical
#print axioms Resilient.deceleration
#print axioms Resilient.crossing
#print axioms Resilient.secants
#print axioms Resilient.derivativeRatio
#print axioms Resilient.slopeBound
