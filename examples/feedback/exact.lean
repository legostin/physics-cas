-- Matrix projections and chosen portfolio bounds, or corrected echo bounds.
-- Python checks compilation, graph witnesses, portfolio coverage and time tails.
import PhysicsCAS.Feedback

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-3 : ℝ) * z0 + (-1 : ℝ) * z1 ≤ (-711/16 : ℝ) →
  (-1 : ℝ) * z0 + (3 : ℝ) * z1 ≤ (-117/16 : ℝ) →
  (-1 : ℝ) * z0 ≤ (-225/16 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 z3 z4 z5 h0 h1
  linear_combination (3/10 : ℝ) * h0 + (1/10 : ℝ) * h1

def claim1 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (3 : ℝ) * z0 + (1 : ℝ) * z1 ≤ (711/16 : ℝ) →
  (1 : ℝ) * z0 + (-3 : ℝ) * z1 ≤ (117/16 : ℝ) →
  (1 : ℝ) * z0 ≤ (225/16 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 z2 z3 z4 z5 h0 h1
  linear_combination (3/10 : ℝ) * h0 + (1/10 : ℝ) * h1

def claim2 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-3 : ℝ) * z0 + (-1 : ℝ) * z1 ≤ (-711/16 : ℝ) →
  (1 : ℝ) * z0 + (-3 : ℝ) * z1 ≤ (117/16 : ℝ) →
  (-1 : ℝ) * z1 ≤ (-9/4 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 z1 z2 z3 z4 z5 h0 h1
  linear_combination (1/10 : ℝ) * h0 + (3/10 : ℝ) * h1

def claim3 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (3 : ℝ) * z0 + (1 : ℝ) * z1 ≤ (711/16 : ℝ) →
  (-1 : ℝ) * z0 + (3 : ℝ) * z1 ≤ (-117/16 : ℝ) →
  (1 : ℝ) * z1 ≤ (9/4 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro z0 z1 z2 z3 z4 z5 h0 h1
  linear_combination (1/10 : ℝ) * h0 + (3/10 : ℝ) * h1

def claim4 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1 : ℝ) * z2 ≤ (-3 : ℝ) →
  (-1 : ℝ) * z2 ≤ (-3 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro z0 z1 z2 z3 z4 z5 h0
  linear_combination (1 : ℝ) * h0

def claim5 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1 : ℝ) * z2 ≤ (3 : ℝ) →
  (1 : ℝ) * z2 ≤ (3 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  intro z0 z1 z2 z3 z4 z5 h0
  linear_combination (1 : ℝ) * h0

def claim6 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-3 : ℝ) * z3 + (-1 : ℝ) * z4 ≤ (-237/16 : ℝ) →
  (-1 : ℝ) * z3 + (3 : ℝ) * z4 ≤ (351/16 : ℝ) →
  (-1 : ℝ) * z3 ≤ (-9/4 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  intro z0 z1 z2 z3 z4 z5 h0 h1
  linear_combination (3/10 : ℝ) * h0 + (1/10 : ℝ) * h1

def claim7 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (3 : ℝ) * z3 + (1 : ℝ) * z4 ≤ (237/16 : ℝ) →
  (1 : ℝ) * z3 + (-3 : ℝ) * z4 ≤ (-351/16 : ℝ) →
  (1 : ℝ) * z3 ≤ (9/4 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  intro z0 z1 z2 z3 z4 z5 h0 h1
  linear_combination (3/10 : ℝ) * h0 + (1/10 : ℝ) * h1

def claim8 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-3 : ℝ) * z3 + (-1 : ℝ) * z4 ≤ (-237/16 : ℝ) →
  (1 : ℝ) * z3 + (-3 : ℝ) * z4 ≤ (-351/16 : ℝ) →
  (-1 : ℝ) * z4 ≤ (-129/16 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  intro z0 z1 z2 z3 z4 z5 h0 h1
  linear_combination (1/10 : ℝ) * h0 + (3/10 : ℝ) * h1

def claim9 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (3 : ℝ) * z3 + (1 : ℝ) * z4 ≤ (237/16 : ℝ) →
  (-1 : ℝ) * z3 + (3 : ℝ) * z4 ≤ (351/16 : ℝ) →
  (1 : ℝ) * z4 ≤ (129/16 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  intro z0 z1 z2 z3 z4 z5 h0 h1
  linear_combination (1/10 : ℝ) * h0 + (3/10 : ℝ) * h1

def claim10 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1 : ℝ) * z5 ≤ (-1 : ℝ) →
  (-1 : ℝ) * z5 ≤ (-1 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  intro z0 z1 z2 z3 z4 z5 h0
  linear_combination (1 : ℝ) * h0

def claim11 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1 : ℝ) * z5 ≤ (1 : ℝ) →
  (1 : ℝ) * z5 ≤ (1 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  intro z0 z1 z2 z3 z4 z5 h0
  linear_combination (1 : ℝ) * h0

def claim12 : Prop :=
  (225/16 : ℝ) * (1 : ℝ) + (9/4 : ℝ) * (-3 : ℝ) = (117/16 : ℝ) * (1 : ℝ) ∧
  (9/4 : ℝ) * (1 : ℝ) + (129/16 : ℝ) * (-3 : ℝ) = (117/16 : ℝ) * (-3 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (225/16 : ℝ) * (3 : ℝ) + (9/4 : ℝ) * (1 : ℝ) = (237/16 : ℝ) * (3 : ℝ) ∧
  (9/4 : ℝ) * (3 : ℝ) + (129/16 : ℝ) * (1 : ℝ) = (237/16 : ℝ) * (1 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ, (3 : ℝ) * z0 + (1 : ℝ) * z1 ≤ (711/16 : ℝ) →
  (-3 : ℝ) * z6 + (-1 : ℝ) * z7 ≤ (-711/16 : ℝ) →
  (-1 : ℝ) * z0 + (3 : ℝ) * z1 ≤ (-117/16 : ℝ) →
  (1 : ℝ) * z6 + (-3 : ℝ) * z7 ≤ (117/16 : ℝ) →
  (1 : ℝ) * z1 + (-1 : ℝ) * z7 ≤ (0 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 h0 h1 h2 h3
  linear_combination (1/10 : ℝ) * h0 + (1/10 : ℝ) * h1 + (3/10 : ℝ) * h2 + (3/10 : ℝ) * h3

def claim15 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ, (3 : ℝ) * z3 + (1 : ℝ) * z4 ≤ (237/16 : ℝ) →
  (-3 : ℝ) * z9 + (-1 : ℝ) * z10 ≤ (-237/16 : ℝ) →
  (1 : ℝ) * z3 + (-3 : ℝ) * z4 ≤ (-351/16 : ℝ) →
  (-1 : ℝ) * z9 + (3 : ℝ) * z10 ≤ (351/16 : ℝ) →
  (1 : ℝ) * z3 + (-1 : ℝ) * z9 ≤ (0 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 h0 h1 h2 h3
  linear_combination (3/10 : ℝ) * h0 + (3/10 : ℝ) * h1 + (1/10 : ℝ) * h2 + (1/10 : ℝ) * h3

theorem constraints : ((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ claim7))) ∧ (((claim8 ∧ claim9) ∧ (claim10 ∧ claim11)) ∧ ((claim12 ∧ claim13) ∧ (claim14 ∧ claim15)))) :=
  ⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, check7⟩⟩⟩, ⟨⟨⟨check8, check9⟩, ⟨check10, check11⟩⟩, ⟨⟨check12, check13⟩, ⟨check14, check15⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Feedback.common
#print axioms Feedback.spectrum
#print axioms Feedback.rotate
#print axioms Feedback.echo
#print axioms Feedback.loop
#print axioms Feedback.stencil
#print axioms Feedback.quadratic
