-- Scale laws on two unknown curves. Matrix assembly, coverage and
-- translation of observations into polynomials are external.
import PhysicsCAS.Relations

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  0 ≤ (3/5 : ℝ) ∧
  0 ≤ (2/5 : ℝ) ∧
  (1 : ℝ) * (3/5 : ℝ) + (1 : ℝ) * (2/5 : ℝ) = (1 : ℝ) ∧
  (1 : ℝ) * (2/5 : ℝ) = (2/5 : ℝ) ∧
  (1 : ℝ) * (3/5 : ℝ) = (3/5 : ℝ) ∧
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ) ∧
  (1 : ℝ) * (2/5 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ) * (2/5 : ℝ) ≤ (0 : ℝ) ∧
  (1 : ℝ) * (3/5 : ℝ) ≤ (3/5 : ℝ) ∧
  (-1 : ℝ) * (3/5 : ℝ) ≤ (-3/10 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  0 ≤ (3/5 : ℝ) ∧
  0 ≤ (2/5 : ℝ) ∧
  (1 : ℝ) * (3/5 : ℝ) + (1 : ℝ) * (2/5 : ℝ) = (1 : ℝ) ∧
  (1 : ℝ) * (2/5 : ℝ) = (2/5 : ℝ) ∧
  (1 : ℝ) * (3/5 : ℝ) = (3/5 : ℝ) ∧
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ) ∧
  (1 : ℝ) * (2/5 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ) * (2/5 : ℝ) ≤ (0 : ℝ) ∧
  (1 : ℝ) * (3/5 : ℝ) ≤ (3/5 : ℝ) ∧
  (-1 : ℝ) * (3/5 : ℝ) ≤ (-3/10 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, (1 : ℝ) * z0 ≤ (1 : ℝ) →
  (1 : ℝ) * z1 ≤ (1 : ℝ) →
  (1 : ℝ) * z2 ≤ (3/5 : ℝ) →
  (1 : ℝ) * z5 ≤ (1 : ℝ) →
  (-1 : ℝ) * z5 ≤ (-1 : ℝ) →
  (1 : ℝ) * z6 ≤ (1 : ℝ) →
  (1 : ℝ) * z3 + (-1 : ℝ) * z8 ≤ (1/50 : ℝ) →
  (-1 : ℝ) * z4 + (1 : ℝ) * z9 ≤ (1/50 : ℝ) →
  (11/3900 : ℝ) * z0 + (11/3900 : ℝ) * z1 + (2/13 : ℝ) * z2 + (10/39 : ℝ) * z3 + (-16/39 : ℝ) * z4 + (-589/3900 : ℝ) * z5 + (37/1300 : ℝ) * z6 + (-10/39 : ℝ) * z8 + (16/39 : ℝ) * z9 ≤ (-11/975 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 h0 h1 h2 h3 h4 h5 h6 h7
  linear_combination (11/3900 : ℝ) * h0 + (11/3900 : ℝ) * h1 + (2/13 : ℝ) * h2 + (11/3900 : ℝ) * h3 + (2/13 : ℝ) * h4 + (37/1300 : ℝ) * h5 + (10/39 : ℝ) * h6 + (16/39 : ℝ) * h7

def claim3 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x → x ≤ (1 : ℝ) → 0 ≤ (11/3900 : ℝ) * x^0 + (11/3900 : ℝ) * x^1

private theorem check3 : claim3 := by
  unfold claim3
  intro x h k
  refine ScaleLaw.segment 1 (by norm_num) (fun s t => (11/3900 : ℝ) * s^0 * t^1 + (11/1950 : ℝ) * s^1 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim4 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x → x ≤ (1/4 : ℝ) → 0 ≤ (37/1300 : ℝ) * x^0 + (-589/3900 : ℝ) * x^1 + (8/39 : ℝ) * x^2

private theorem check4 : claim4 := by
  unfold claim4
  intro x h k
  refine ScaleLaw.segment 2 (by norm_num) (fun s t => (37/1300 : ℝ) * s^0 * t^2 + (23/1200 : ℝ) * s^1 * t^1 + (11/3120 : ℝ) * s^2 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim5 : Prop :=
  ∀ x : ℝ, (1/4 : ℝ) ≤ x → x ≤ (3/8 : ℝ) → 0 ≤ (37/1300 : ℝ) * x^0 + (-589/3900 : ℝ) * x^1 + (8/39 : ℝ) * x^2

private theorem check5 : claim5 := by
  unfold claim5
  intro x h k
  refine ScaleLaw.segment 2 (by norm_num) (fun s t => (11/3120 : ℝ) * s^0 * t^2 + (31/31200 : ℝ) * s^1 * t^1 + (7/10400 : ℝ) * s^2 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim6 : Prop :=
  ∀ x : ℝ, (3/8 : ℝ) ≤ x → x ≤ (1/2 : ℝ) → 0 ≤ (37/1300 : ℝ) * x^0 + (-589/3900 : ℝ) * x^1 + (8/39 : ℝ) * x^2

private theorem check6 : claim6 := by
  unfold claim6
  intro x h k
  refine ScaleLaw.segment 2 (by norm_num) (fun s t => (7/10400 : ℝ) * s^0 * t^2 + (53/31200 : ℝ) * s^1 * t^1 + (11/2600 : ℝ) * s^2 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim7 : Prop :=
  ∀ x : ℝ, (1/2 : ℝ) ≤ x → x ≤ (1 : ℝ) → 0 ≤ (37/1300 : ℝ) * x^0 + (-589/3900 : ℝ) * x^1 + (8/39 : ℝ) * x^2

private theorem check7 : claim7 := by
  unfold claim7
  intro x h k
  refine ScaleLaw.segment 2 (by norm_num) (fun s t => (11/2600 : ℝ) * s^0 * t^2 + (277/7800 : ℝ) * s^1 * t^1 + (161/1950 : ℝ) * s^2 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim8 : Prop :=
  (-11/975 : ℝ) < 0 ∧
  0 ≤ (11/3900 : ℝ) ∧
  0 ≤ (11/3900 : ℝ) ∧
  (-113/650 : ℝ) < (-51/325 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  0 ≤ (3/5 : ℝ) ∧
  0 ≤ (2/5 : ℝ) ∧
  (1 : ℝ) * (3/5 : ℝ) + (1 : ℝ) * (2/5 : ℝ) = (1 : ℝ) ∧
  (1 : ℝ) * (2/5 : ℝ) = (2/5 : ℝ) ∧
  (1 : ℝ) * (3/5 : ℝ) = (3/5 : ℝ) ∧
  (1 : ℝ) * (3/5 : ℝ) = (3/5 : ℝ) ∧
  0 ≤ (3/5 : ℝ) ∧
  0 ≤ (2/5 : ℝ) ∧
  (1 : ℝ) * (3/5 : ℝ) + (1 : ℝ) * (2/5 : ℝ) = (1 : ℝ) ∧
  (1 : ℝ) * (2/5 : ℝ) = (2/5 : ℝ) ∧
  (1 : ℝ) * (3/5 : ℝ) = (3/5 : ℝ) ∧
  (1 : ℝ) * (3/5 : ℝ) = (3/5 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ) ∧
  (1 : ℝ) * (2/5 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ) * (2/5 : ℝ) ≤ (0 : ℝ) ∧
  (1 : ℝ) * (3/5 : ℝ) ≤ (3/5 : ℝ) ∧
  (-1 : ℝ) * (3/5 : ℝ) ≤ (-3/10 : ℝ) ∧
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ) ∧
  (1 : ℝ) * (2/5 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ) * (2/5 : ℝ) ≤ (0 : ℝ) ∧
  (1 : ℝ) * (3/5 : ℝ) ≤ (3/5 : ℝ) ∧
  (-1 : ℝ) * (3/5 : ℝ) ≤ (-3/10 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  (1 : ℝ) * (3/5 : ℝ) + (-1 : ℝ) * (3/5 : ℝ) ≤ (1/50 : ℝ) ∧
  (-1 : ℝ) * (3/5 : ℝ) + (1 : ℝ) * (3/5 : ℝ) ≤ (1/50 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  0 ≤ (3/5 : ℝ) ∧
  0 ≤ (2/5 : ℝ) ∧
  (1 : ℝ) * (3/5 : ℝ) + (1 : ℝ) * (2/5 : ℝ) = (1 : ℝ) ∧
  (1 : ℝ) * (2/5 : ℝ) = (2/5 : ℝ) ∧
  (1 : ℝ) * (3/5 : ℝ) = (3/5 : ℝ) ∧
  (1 : ℝ) * (3/5 : ℝ) = (3/5 : ℝ) ∧
  0 ≤ (12/25 : ℝ) ∧
  0 ≤ (1/25 : ℝ) ∧
  0 ≤ (24/25 : ℝ) ∧
  (1 : ℝ) * (12/25 : ℝ) + (1 : ℝ) * (1/25 : ℝ) + (1/2 : ℝ) * (24/25 : ℝ) = (1 : ℝ) ∧
  (1 : ℝ) * (1/25 : ℝ) + (1 : ℝ) * (24/25 : ℝ) = (1 : ℝ) ∧
  (1 : ℝ) * (12/25 : ℝ) = (12/25 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (1 : ℝ) * (12/25 : ℝ) + (1/2 : ℝ) * (1/25 : ℝ) + (1/8 : ℝ) * (24/25 : ℝ) = (31/50 : ℝ) ∧
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ) ∧
  (1 : ℝ) * (2/5 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ) * (2/5 : ℝ) ≤ (0 : ℝ) ∧
  (1 : ℝ) * (3/5 : ℝ) ≤ (3/5 : ℝ) ∧
  (-1 : ℝ) * (3/5 : ℝ) ≤ (-3/10 : ℝ) ∧
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ) ∧
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ) ∧
  (1 : ℝ) * (12/25 : ℝ) ≤ (3/5 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  (-1 : ℝ) * (12/25 : ℝ) ≤ (-3/10 : ℝ) ∧
  (1 : ℝ) * (3/5 : ℝ) + (-1 : ℝ) * (31/50 : ℝ) ≤ (1/50 : ℝ) ∧
  (-1 : ℝ) * (3/5 : ℝ) + (1 : ℝ) * (31/50 : ℝ) ≤ (1/50 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

theorem constraints : (((claim0 ∧ (claim1 ∧ claim2)) ∧ ((claim3 ∧ claim4) ∧ (claim5 ∧ claim6))) ∧ (((claim7 ∧ claim8) ∧ (claim9 ∧ claim10)) ∧ ((claim11 ∧ claim12) ∧ (claim13 ∧ claim14)))) :=
  ⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨⟨check3, check4⟩, ⟨check5, check6⟩⟩⟩, ⟨⟨⟨check7, check8⟩, ⟨check9, check10⟩⟩, ⟨⟨check11, check12⟩, ⟨check13, check14⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
