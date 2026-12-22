-- Scale laws on two unknown curves. Matrix assembly, coverage and
-- translation of observations into polynomials are external.
import PhysicsCAS.Relations

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 : ℝ, (1 : ℝ) * z0 ≤ (1 : ℝ) →
  (1 : ℝ) * z1 ≤ (3 : ℝ) →
  (-1 : ℝ) * z1 ≤ (-3 : ℝ) →
  (1 : ℝ) * z2 ≤ (1 : ℝ) →
  (1/4 : ℝ) * z0 + (-5/12 : ℝ) * z1 + (1/2 : ℝ) * z2 ≤ (-1/2 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 z3 z4 z5 z6 h0 h1 h2 h3
  linear_combination (1/4 : ℝ) * h0 + (1/12 : ℝ) * h1 + (1/2 : ℝ) * h2 + (1/2 : ℝ) * h3

def claim1 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x → x ≤ (2 : ℝ) → 0 ≤ (1/12 : ℝ) * x^0 + (1/4 : ℝ) * x^1

private theorem check1 : claim1 := by
  unfold claim1
  intro x h k
  refine ScaleLaw.segment 1 (by norm_num) (fun s t => (1/12 : ℝ) * s^0 * t^1 + (7/12 : ℝ) * s^1 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim2 : Prop :=
  (-1/2 : ℝ) < 0 ∧
  0 ≤ (1/4 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  0 ≤ (1/27 : ℝ) ∧
  0 ≤ (139/3375 : ℝ) ∧
  0 ≤ (2341/4500 : ℝ) ∧
  0 ≤ (55/216 : ℝ) ∧
  0 ≤ (19/216 : ℝ) ∧
  0 ≤ (262/125 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) + (1/4 : ℝ) * (139/3375 : ℝ) + (1/2 : ℝ) * (2341/4500 : ℝ) + (1 : ℝ) * (55/216 : ℝ) + (2 : ℝ) * (19/216 : ℝ) + (1/8 : ℝ) * (262/125 : ℝ) = (1 : ℝ) ∧
  (1 : ℝ) * (139/3375 : ℝ) + (1 : ℝ) * (2341/4500 : ℝ) + (1 : ℝ) * (55/216 : ℝ) + (1 : ℝ) * (19/216 : ℝ) + (1 : ℝ) * (262/125 : ℝ) = (3 : ℝ) ∧
  (1/3 : ℝ) * (139/3375 : ℝ) + (1/3 : ℝ) * (2341/4500 : ℝ) + (1/3 : ℝ) * (55/216 : ℝ) + (1/3 : ℝ) * (19/216 : ℝ) + (1/3 : ℝ) * (262/125 : ℝ) = (1 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) + (1/4 : ℝ) * (2341/4500 : ℝ) + (3/4 : ℝ) * (55/216 : ℝ) + (7/4 : ℝ) * (19/216 : ℝ) = (64/125 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) + (1/2 : ℝ) * (55/216 : ℝ) + (3/2 : ℝ) * (19/216 : ℝ) = (8/27 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) + (1 : ℝ) * (19/216 : ℝ) = (1/8 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  (1 : ℝ) * (1/27 : ℝ) = (1/27 : ℝ) ∧
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ) ∧
  (1 : ℝ) * (3 : ℝ) ≤ (3 : ℝ) ∧
  (-1 : ℝ) * (3 : ℝ) ≤ (-3 : ℝ) ∧
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ) ∧
  (1 : ℝ) * (64/125 : ℝ) ≤ (64/125 : ℝ) ∧
  (-1 : ℝ) * (64/125 : ℝ) ≤ (-64/125 : ℝ) ∧
  (1 : ℝ) * (8/27 : ℝ) ≤ (8/27 : ℝ) ∧
  (-1 : ℝ) * (8/27 : ℝ) ≤ (-8/27 : ℝ) ∧
  (1 : ℝ) * (1/8 : ℝ) ≤ (1/8 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  (-1 : ℝ) * (1/8 : ℝ) ≤ (-1/8 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) ≤ (1/27 : ℝ) ∧
  (-1 : ℝ) * (1/27 : ℝ) ≤ (-1/27 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 : ℝ, (1 : ℝ) * z0 ≤ (1 : ℝ) →
  (1 : ℝ) * z1 ≤ (3 : ℝ) →
  (1 : ℝ) * z4 ≤ (8/27 : ℝ) →
  (1 : ℝ) * z5 ≤ (1/8 : ℝ) →
  (-1 : ℝ) * z8 ≤ (-1/3 : ℝ) →
  (61/5184 : ℝ) * z0 + (61/15552 : ℝ) * z1 + (1/3 : ℝ) * z4 + (1/6 : ℝ) * z5 + (-1/2 : ℝ) * z8 ≤ (-61/2592 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 h0 h1 h2 h3 h4
  linear_combination (61/5184 : ℝ) * h0 + (61/15552 : ℝ) * h1 + (1/3 : ℝ) * h2 + (1/6 : ℝ) * h3 + (1/2 : ℝ) * h4

def claim7 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x → x ≤ (1/2 : ℝ) → 0 ≤ (61/15552 : ℝ) * x^0 + (61/5184 : ℝ) * x^1

private theorem check7 : claim7 := by
  unfold claim7
  intro x h k
  refine ScaleLaw.segment 1 (by norm_num) (fun s t => (61/15552 : ℝ) * s^0 * t^1 + (305/31104 : ℝ) * s^1 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim8 : Prop :=
  ∀ x : ℝ, (1/2 : ℝ) ≤ x → x ≤ (2/3 : ℝ) → 0 ≤ (-2531/15552 : ℝ) * x^0 + (1789/5184 : ℝ) * x^1

private theorem check8 : claim8 := by
  unfold claim8
  intro x h k
  refine ScaleLaw.segment 1 (by norm_num) (fun s t => (305/31104 : ℝ) * s^0 * t^1 + (349/5184 : ℝ) * s^1 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim9 : Prop :=
  ∀ x : ℝ, (2/3 : ℝ) ≤ x → x ≤ (1 : ℝ) → 0 ≤ (2653/15552 : ℝ) * x^0 + (-803/5184 : ℝ) * x^1

private theorem check9 : claim9 := by
  unfold claim9
  intro x h k
  refine ScaleLaw.segment 1 (by norm_num) (fun s t => (349/5184 : ℝ) * s^0 * t^1 + (61/3888 : ℝ) * s^1 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim10 : Prop :=
  ∀ x : ℝ, (1 : ℝ) ≤ x → x ≤ (2 : ℝ) → 0 ≤ (61/15552 : ℝ) * x^0 + (61/5184 : ℝ) * x^1

private theorem check10 : claim10 := by
  unfold claim10
  intro x h k
  refine ScaleLaw.segment 1 (by norm_num) (fun s t => (61/3888 : ℝ) * s^0 * t^1 + (427/15552 : ℝ) * s^1 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim11 : Prop :=
  (-61/2592 : ℝ) < 0 ∧
  0 ≤ (61/5184 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 : ℝ, (1 : ℝ) * z0 ≤ (1 : ℝ) →
  (1 : ℝ) * z1 ≤ (3 : ℝ) →
  (-1 : ℝ) * z1 ≤ (-3 : ℝ) →
  (1 : ℝ) * z2 ≤ (1 : ℝ) →
  (1/12 : ℝ) * z0 + (-11/36 : ℝ) * z1 + (2/3 : ℝ) * z2 ≤ (-1/6 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  intro z0 z1 z2 z3 z4 z5 z6 h0 h1 h2 h3
  linear_combination (1/12 : ℝ) * h0 + (1/36 : ℝ) * h1 + (1/3 : ℝ) * h2 + (2/3 : ℝ) * h3

def claim13 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x → x ≤ (2 : ℝ) → 0 ≤ (1/36 : ℝ) * x^0 + (1/12 : ℝ) * x^1

private theorem check13 : claim13 := by
  unfold claim13
  intro x h k
  refine ScaleLaw.segment 1 (by norm_num) (fun s t => (1/36 : ℝ) * s^0 * t^1 + (7/36 : ℝ) * s^1 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim14 : Prop :=
  (-1/6 : ℝ) < 0 ∧
  0 ≤ (1/12 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 : ℝ, (1 : ℝ) * z0 ≤ (1 : ℝ) →
  (1 : ℝ) * z1 ≤ (3 : ℝ) →
  (-1 : ℝ) * z1 ≤ (-3 : ℝ) →
  (1 : ℝ) * z2 ≤ (1 : ℝ) →
  (3/20 : ℝ) * z0 + (-7/20 : ℝ) * z1 + (3/5 : ℝ) * z2 ≤ (-3/10 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  intro z0 z1 z2 z3 z4 z5 z6 h0 h1 h2 h3
  linear_combination (3/20 : ℝ) * h0 + (1/20 : ℝ) * h1 + (2/5 : ℝ) * h2 + (3/5 : ℝ) * h3

def claim16 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x → x ≤ (2 : ℝ) → 0 ≤ (1/20 : ℝ) * x^0 + (3/20 : ℝ) * x^1

private theorem check16 : claim16 := by
  unfold claim16
  intro x h k
  refine ScaleLaw.segment 1 (by norm_num) (fun s t => (1/20 : ℝ) * s^0 * t^1 + (7/20 : ℝ) * s^1 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim17 : Prop :=
  (-3/10 : ℝ) < 0 ∧
  0 ≤ (3/20 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 : ℝ, (1 : ℝ) * z0 ≤ (1 : ℝ) →
  (1 : ℝ) * z1 ≤ (3 : ℝ) →
  (-1 : ℝ) * z1 ≤ (-3 : ℝ) →
  (1 : ℝ) * z2 ≤ (1 : ℝ) →
  (1/12 : ℝ) * z0 + (-11/36 : ℝ) * z1 + (2/3 : ℝ) * z2 ≤ (-1/6 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  intro z0 z1 z2 z3 z4 z5 z6 h0 h1 h2 h3
  linear_combination (1/12 : ℝ) * h0 + (1/36 : ℝ) * h1 + (1/3 : ℝ) * h2 + (2/3 : ℝ) * h3

def claim19 : Prop :=
  (-1/6 : ℝ) < 0 ∧
  0 ≤ (1/12 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 : ℝ, (1 : ℝ) * z0 ≤ (1 : ℝ) →
  (1 : ℝ) * z1 ≤ (3 : ℝ) →
  (-1 : ℝ) * z1 ≤ (-3 : ℝ) →
  (1 : ℝ) * z2 ≤ (1 : ℝ) →
  (3/20 : ℝ) * z0 + (-7/20 : ℝ) * z1 + (3/5 : ℝ) * z2 ≤ (-3/10 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  intro z0 z1 z2 z3 z4 z5 z6 h0 h1 h2 h3
  linear_combination (3/20 : ℝ) * h0 + (1/20 : ℝ) * h1 + (2/5 : ℝ) * h2 + (3/5 : ℝ) * h3

def claim21 : Prop :=
  (-3/10 : ℝ) < 0 ∧
  0 ≤ (3/20 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 : ℝ, (1 : ℝ) * z0 ≤ (1 : ℝ) →
  (1 : ℝ) * z1 ≤ (3 : ℝ) →
  (-1 : ℝ) * z2 ≤ (-1 : ℝ) →
  (3/28 : ℝ) * z0 + (5/28 : ℝ) * z1 + (-6/7 : ℝ) * z2 ≤ (-3/14 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  intro z0 z1 z2 z3 z4 z5 z6 h0 h1 h2
  linear_combination (3/28 : ℝ) * h0 + (5/28 : ℝ) * h1 + (6/7 : ℝ) * h2

def claim23 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x → x ≤ (2 : ℝ) → 0 ≤ (1/28 : ℝ) * x^0 + (3/28 : ℝ) * x^1

private theorem check23 : claim23 := by
  unfold claim23
  intro x h k
  refine ScaleLaw.segment 1 (by norm_num) (fun s t => (1/28 : ℝ) * s^0 * t^1 + (1/4 : ℝ) * s^1 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim24 : Prop :=
  (-3/14 : ℝ) < 0 ∧
  0 ≤ (3/28 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 : ℝ, (1 : ℝ) * z0 ≤ (1 : ℝ) →
  (1 : ℝ) * z1 ≤ (3 : ℝ) →
  (-1 : ℝ) * z2 ≤ (-1 : ℝ) →
  (3/44 : ℝ) * z0 + (9/44 : ℝ) * z1 + (-9/11 : ℝ) * z2 ≤ (-3/22 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  intro z0 z1 z2 z3 z4 z5 z6 h0 h1 h2
  linear_combination (3/44 : ℝ) * h0 + (9/44 : ℝ) * h1 + (9/11 : ℝ) * h2

def claim26 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x → x ≤ (2 : ℝ) → 0 ≤ (1/44 : ℝ) * x^0 + (3/44 : ℝ) * x^1

private theorem check26 : claim26 := by
  unfold claim26
  intro x h k
  refine ScaleLaw.segment 1 (by norm_num) (fun s t => (1/44 : ℝ) * s^0 * t^1 + (7/44 : ℝ) * s^1 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim27 : Prop :=
  (-3/22 : ℝ) < 0 ∧
  0 ≤ (3/44 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  norm_num

def claim28 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 : ℝ, (1 : ℝ) * z0 ≤ (1 : ℝ) →
  (1 : ℝ) * z1 ≤ (3 : ℝ) →
  (-1 : ℝ) * z2 ≤ (-1 : ℝ) →
  (1/20 : ℝ) * z0 + (13/60 : ℝ) * z1 + (-4/5 : ℝ) * z2 ≤ (-1/10 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  intro z0 z1 z2 z3 z4 z5 z6 h0 h1 h2
  linear_combination (1/20 : ℝ) * h0 + (13/60 : ℝ) * h1 + (4/5 : ℝ) * h2

def claim29 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x → x ≤ (2 : ℝ) → 0 ≤ (1/60 : ℝ) * x^0 + (1/20 : ℝ) * x^1

private theorem check29 : claim29 := by
  unfold claim29
  intro x h k
  refine ScaleLaw.segment 1 (by norm_num) (fun s t => (1/60 : ℝ) * s^0 * t^1 + (7/60 : ℝ) * s^1 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim30 : Prop :=
  (-1/10 : ℝ) < 0 ∧
  0 ≤ (1/20 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  0 ≤ (1/27 : ℝ) ∧
  0 ≤ (139/3375 : ℝ) ∧
  0 ≤ (2341/4500 : ℝ) ∧
  0 ≤ (55/216 : ℝ) ∧
  0 ≤ (19/216 : ℝ) ∧
  0 ≤ (262/125 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) + (1/4 : ℝ) * (139/3375 : ℝ) + (1/2 : ℝ) * (2341/4500 : ℝ) + (1 : ℝ) * (55/216 : ℝ) + (2 : ℝ) * (19/216 : ℝ) + (1/8 : ℝ) * (262/125 : ℝ) = (1 : ℝ) ∧
  (1 : ℝ) * (139/3375 : ℝ) + (1 : ℝ) * (2341/4500 : ℝ) + (1 : ℝ) * (55/216 : ℝ) + (1 : ℝ) * (19/216 : ℝ) + (1 : ℝ) * (262/125 : ℝ) = (3 : ℝ) ∧
  (1/3 : ℝ) * (139/3375 : ℝ) + (1/3 : ℝ) * (2341/4500 : ℝ) + (1/3 : ℝ) * (55/216 : ℝ) + (1/3 : ℝ) * (19/216 : ℝ) + (1/3 : ℝ) * (262/125 : ℝ) = (1 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) + (1/4 : ℝ) * (2341/4500 : ℝ) + (3/4 : ℝ) * (55/216 : ℝ) + (7/4 : ℝ) * (19/216 : ℝ) = (64/125 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) + (1/2 : ℝ) * (55/216 : ℝ) + (3/2 : ℝ) * (19/216 : ℝ) = (8/27 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) + (1 : ℝ) * (19/216 : ℝ) = (1/8 : ℝ)

private theorem check31 : claim31 := by
  unfold claim31
  norm_num

def claim32 : Prop :=
  (1 : ℝ) * (1/27 : ℝ) = (1/27 : ℝ) ∧
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ) ∧
  (1 : ℝ) * (3 : ℝ) ≤ (3 : ℝ) ∧
  (-1 : ℝ) * (3 : ℝ) ≤ (-3 : ℝ) ∧
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ) ∧
  (1 : ℝ) * (64/125 : ℝ) ≤ (64/125 : ℝ) ∧
  (-1 : ℝ) * (64/125 : ℝ) ≤ (-64/125 : ℝ) ∧
  (1 : ℝ) * (8/27 : ℝ) ≤ (8/27 : ℝ) ∧
  (-1 : ℝ) * (8/27 : ℝ) ≤ (-8/27 : ℝ) ∧
  (1 : ℝ) * (1/8 : ℝ) ≤ (1/8 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  norm_num

def claim33 : Prop :=
  (-1 : ℝ) * (1/8 : ℝ) ≤ (-1/8 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) ≤ (1/27 : ℝ) ∧
  (-1 : ℝ) * (1/27 : ℝ) ≤ (-1/27 : ℝ)

private theorem check33 : claim33 := by
  unfold claim33
  norm_num

def claim34 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 : ℝ, (1 : ℝ) * z0 ≤ (1 : ℝ) →
  (1 : ℝ) * z1 ≤ (3 : ℝ) →
  (-1 : ℝ) * z1 ≤ (-3 : ℝ) →
  (1 : ℝ) * z3 ≤ (64/125 : ℝ) →
  (1 : ℝ) * z4 ≤ (8/27 : ℝ) →
  (1 : ℝ) * z5 ≤ (1/8 : ℝ) →
  (-1 : ℝ) * z8 ≤ (-1/3 : ℝ) →
  (187241/6925500 : ℝ) * z0 + (20741/20776500 : ℝ) * z1 + (28/513 : ℝ) * z3 + (112/513 : ℝ) * z4 + (320/1539 : ℝ) * z5 + (-256/513 : ℝ) * z8 ≤ (-61241/3462750 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 h0 h1 h2 h3 h4 h5 h6
  linear_combination (187241/6925500 : ℝ) * h0 + (61241/20776500 : ℝ) * h1 + (1/513 : ℝ) * h2 + (28/513 : ℝ) * h3 + (112/513 : ℝ) * h4 + (320/1539 : ℝ) * h5 + (256/513 : ℝ) * h6

def claim35 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x → x ≤ (1/4 : ℝ) → 0 ≤ (20741/20776500 : ℝ) * x^0 + (187241/6925500 : ℝ) * x^1 + (-256/1539 : ℝ) * x^3

private theorem check35 : claim35 := by
  unfold claim35
  intro x h k
  refine ScaleLaw.segment 3 (by norm_num) (fun s t => (20741/20776500 : ℝ) * s^0 * t^3 + (54041/5540400 : ℝ) * s^1 * t^2 + (76241/4617000 : ℝ) * s^2 * t^1 + (428687/83106000 : ℝ) * s^3 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim36 : Prop :=
  ∀ x : ℝ, (1/4 : ℝ) ≤ x → x ≤ (1/2 : ℝ) → 0 ≤ (-262759/20776500 : ℝ) * x^0 + (565241/6925500 : ℝ) * x^1 + (-256/1539 : ℝ) * x^3

private theorem check36 : claim36 := by
  unfold claim36
  intro x h k
  refine ScaleLaw.segment 3 (by norm_num) (fun s t => (428687/83106000 : ℝ) * s^0 * t^3 + (97241/3462750 : ℝ) * s^1 * t^2 + (11249/342000 : ℝ) * s^2 * t^1 + (61241/8310600 : ℝ) * s^3 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim37 : Prop :=
  ∀ x : ℝ, (1/2 : ℝ) ≤ x → x ≤ (1 : ℝ) → 0 ≤ (-2530759/20776500 : ℝ) * x^0 + (2077241/6925500 : ℝ) * x^1 + (-256/1539 : ℝ) * x^3

private theorem check37 : claim37 := by
  unfold claim37
  intro x h k
  refine ScaleLaw.segment 3 (by norm_num) (fun s t => (61241/8310600 : ℝ) * s^0 * t^3 + (253241/2308500 : ℝ) * s^1 * t^2 + (1868687/13851000 : ℝ) * s^2 * t^1 + (61241/5194125 : ℝ) * s^3 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim38 : Prop :=
  ∀ x : ℝ, (1 : ℝ) ≤ x → x ≤ (2 : ℝ) → 0 ≤ (61241/20776500 : ℝ) * x^0 + (61241/6925500 : ℝ) * x^1

private theorem check38 : claim38 := by
  unfold claim38
  intro x h k
  refine ScaleLaw.segment 1 (by norm_num) (fun s t => (61241/5194125 : ℝ) * s^0 * t^1 + (428687/20776500 : ℝ) * s^1 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim39 : Prop :=
  (-61241/3462750 : ℝ) < 0 ∧
  0 ≤ (61241/6925500 : ℝ)

private theorem check39 : claim39 := by
  unfold claim39
  norm_num

def claim40 : Prop :=
  0 ≤ (1/27 : ℝ) ∧
  0 ≤ (139/3375 : ℝ) ∧
  0 ≤ (2341/4500 : ℝ) ∧
  0 ≤ (55/216 : ℝ) ∧
  0 ≤ (19/216 : ℝ) ∧
  0 ≤ (262/125 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) + (1/4 : ℝ) * (139/3375 : ℝ) + (1/2 : ℝ) * (2341/4500 : ℝ) + (1 : ℝ) * (55/216 : ℝ) + (2 : ℝ) * (19/216 : ℝ) + (1/8 : ℝ) * (262/125 : ℝ) = (1 : ℝ) ∧
  (1 : ℝ) * (139/3375 : ℝ) + (1 : ℝ) * (2341/4500 : ℝ) + (1 : ℝ) * (55/216 : ℝ) + (1 : ℝ) * (19/216 : ℝ) + (1 : ℝ) * (262/125 : ℝ) = (3 : ℝ) ∧
  (1/3 : ℝ) * (139/3375 : ℝ) + (1/3 : ℝ) * (2341/4500 : ℝ) + (1/3 : ℝ) * (55/216 : ℝ) + (1/3 : ℝ) * (19/216 : ℝ) + (1/3 : ℝ) * (262/125 : ℝ) = (1 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) + (1/4 : ℝ) * (2341/4500 : ℝ) + (3/4 : ℝ) * (55/216 : ℝ) + (7/4 : ℝ) * (19/216 : ℝ) = (64/125 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) + (1/2 : ℝ) * (55/216 : ℝ) + (3/2 : ℝ) * (19/216 : ℝ) = (8/27 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) + (1 : ℝ) * (19/216 : ℝ) = (1/8 : ℝ)

private theorem check40 : claim40 := by
  unfold claim40
  norm_num

def claim41 : Prop :=
  (1 : ℝ) * (1/27 : ℝ) = (1/27 : ℝ) ∧
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ) ∧
  (1 : ℝ) * (3 : ℝ) ≤ (3 : ℝ) ∧
  (-1 : ℝ) * (3 : ℝ) ≤ (-3 : ℝ) ∧
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ) ∧
  (1 : ℝ) * (64/125 : ℝ) ≤ (64/125 : ℝ) ∧
  (-1 : ℝ) * (64/125 : ℝ) ≤ (-64/125 : ℝ) ∧
  (1 : ℝ) * (8/27 : ℝ) ≤ (8/27 : ℝ) ∧
  (-1 : ℝ) * (8/27 : ℝ) ≤ (-8/27 : ℝ) ∧
  (1 : ℝ) * (1/8 : ℝ) ≤ (1/8 : ℝ)

private theorem check41 : claim41 := by
  unfold claim41
  norm_num

def claim42 : Prop :=
  (-1 : ℝ) * (1/8 : ℝ) ≤ (-1/8 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) ≤ (1/27 : ℝ) ∧
  (-1 : ℝ) * (1/27 : ℝ) ≤ (-1/27 : ℝ)

private theorem check42 : claim42 := by
  unfold claim42
  norm_num

def claim43 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 : ℝ, (1 : ℝ) * z0 ≤ (1 : ℝ) →
  (1 : ℝ) * z1 ≤ (3 : ℝ) →
  (1 : ℝ) * z4 ≤ (8/27 : ℝ) →
  (1 : ℝ) * z5 ≤ (1/8 : ℝ) →
  (1 : ℝ) * z6 ≤ (1/27 : ℝ) →
  (1 : ℝ) * z7 ≤ (1/2 : ℝ) →
  (-1 : ℝ) * z8 ≤ (-1/3 : ℝ) →
  (53/41472 : ℝ) * z0 + (53/124416 : ℝ) * z1 + (1/24 : ℝ) * z4 + (3/16 : ℝ) * z5 + (1/48 : ℝ) * z6 + (1/4 : ℝ) * z7 + (-1/2 : ℝ) * z8 ≤ (-53/20736 : ℝ)

private theorem check43 : claim43 := by
  unfold claim43
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 h0 h1 h2 h3 h4 h5 h6
  linear_combination (53/41472 : ℝ) * h0 + (53/124416 : ℝ) * h1 + (1/24 : ℝ) * h2 + (3/16 : ℝ) * h3 + (1/48 : ℝ) * h4 + (1/4 : ℝ) * h5 + (1/2 : ℝ) * h6

def claim44 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x → x ≤ (1/2 : ℝ) → 0 ≤ (53/124416 : ℝ) * x^0 + (53/41472 : ℝ) * x^1

private theorem check44 : claim44 := by
  unfold claim44
  intro x h k
  refine ScaleLaw.segment 1 (by norm_num) (fun s t => (53/124416 : ℝ) * s^0 * t^1 + (265/248832 : ℝ) * s^1 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim45 : Prop :=
  ∀ x : ℝ, (1/2 : ℝ) ≤ x → x ≤ (2/3 : ℝ) → 0 ≤ (-2539/124416 : ℝ) * x^0 + (1781/41472 : ℝ) * x^1

private theorem check45 : claim45 := by
  unfold claim45
  intro x h k
  refine ScaleLaw.segment 1 (by norm_num) (fun s t => (265/248832 : ℝ) * s^0 * t^1 + (341/41472 : ℝ) * s^1 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim46 : Prop :=
  ∀ x : ℝ, (2/3 : ℝ) ≤ x → x ≤ (1 : ℝ) → 0 ≤ (-12907/124416 : ℝ) * x^0 + (12149/41472 : ℝ) * x^1 + (-3/16 : ℝ) * x^2

private theorem check46 : claim46 := by
  unfold claim46
  intro x h k
  refine ScaleLaw.segment 2 (by norm_num) (fun s t => (341/41472 : ℝ) * s^0 * t^2 + (3827/124416 : ℝ) * s^1 * t^1 + (53/31104 : ℝ) * s^2 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim47 : Prop :=
  ∀ x : ℝ, (1 : ℝ) ≤ x → x ≤ (4/3 : ℝ) → 0 ≤ (-36235/124416 : ℝ) * x^0 + (19925/41472 : ℝ) * x^1 + (-3/16 : ℝ) * x^2

private theorem check47 : claim47 := by
  unfold claim47
  intro x h k
  refine ScaleLaw.segment 2 (by norm_num) (fun s t => (53/31104 : ℝ) * s^0 * t^2 + (533/13824 : ℝ) * s^1 * t^1 + (1993/124416 : ℝ) * s^2 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim48 : Prop :=
  ∀ x : ℝ, (4/3 : ℝ) ≤ x → x ≤ (2 : ℝ) → 0 ≤ (5237/124416 : ℝ) * x^0 + (-811/41472 : ℝ) * x^1

private theorem check48 : claim48 := by
  unfold claim48
  intro x h k
  refine ScaleLaw.segment 1 (by norm_num) (fun s t => (1993/124416 : ℝ) * s^0 * t^1 + (371/124416 : ℝ) * s^1 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim49 : Prop :=
  (-53/20736 : ℝ) < 0 ∧
  0 ≤ (53/41472 : ℝ)

private theorem check49 : claim49 := by
  unfold claim49
  norm_num

def claim50 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 : ℝ, (1 : ℝ) * z0 ≤ (1 : ℝ) →
  (1 : ℝ) * z1 ≤ (3 : ℝ) →
  (-1 : ℝ) * z1 ≤ (-3 : ℝ) →
  (1 : ℝ) * z2 ≤ (1 : ℝ) →
  (3/52 : ℝ) * z0 + (-15/52 : ℝ) * z1 + (9/13 : ℝ) * z2 ≤ (-3/26 : ℝ)

private theorem check50 : claim50 := by
  unfold claim50
  intro z0 z1 z2 z3 z4 z5 z6 h0 h1 h2 h3
  linear_combination (3/52 : ℝ) * h0 + (1/52 : ℝ) * h1 + (4/13 : ℝ) * h2 + (9/13 : ℝ) * h3

def claim51 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x → x ≤ (2 : ℝ) → 0 ≤ (1/52 : ℝ) * x^0 + (3/52 : ℝ) * x^1

private theorem check51 : claim51 := by
  unfold claim51
  intro x h k
  refine ScaleLaw.segment 1 (by norm_num) (fun s t => (1/52 : ℝ) * s^0 * t^1 + (7/52 : ℝ) * s^1 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim52 : Prop :=
  (-3/26 : ℝ) < 0 ∧
  0 ≤ (3/52 : ℝ)

private theorem check52 : claim52 := by
  unfold claim52
  norm_num

def claim53 : Prop :=
  0 ≤ (1/27 : ℝ) ∧
  0 ≤ (139/3375 : ℝ) ∧
  0 ≤ (2341/4500 : ℝ) ∧
  0 ≤ (55/216 : ℝ) ∧
  0 ≤ (19/216 : ℝ) ∧
  0 ≤ (262/125 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) + (1/4 : ℝ) * (139/3375 : ℝ) + (1/2 : ℝ) * (2341/4500 : ℝ) + (1 : ℝ) * (55/216 : ℝ) + (2 : ℝ) * (19/216 : ℝ) + (1/8 : ℝ) * (262/125 : ℝ) = (1 : ℝ) ∧
  (1 : ℝ) * (139/3375 : ℝ) + (1 : ℝ) * (2341/4500 : ℝ) + (1 : ℝ) * (55/216 : ℝ) + (1 : ℝ) * (19/216 : ℝ) + (1 : ℝ) * (262/125 : ℝ) = (3 : ℝ) ∧
  (1/3 : ℝ) * (139/3375 : ℝ) + (1/3 : ℝ) * (2341/4500 : ℝ) + (1/3 : ℝ) * (55/216 : ℝ) + (1/3 : ℝ) * (19/216 : ℝ) + (1/3 : ℝ) * (262/125 : ℝ) = (1 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) + (1/4 : ℝ) * (2341/4500 : ℝ) + (3/4 : ℝ) * (55/216 : ℝ) + (7/4 : ℝ) * (19/216 : ℝ) = (64/125 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) + (1/2 : ℝ) * (55/216 : ℝ) + (3/2 : ℝ) * (19/216 : ℝ) = (8/27 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) + (1 : ℝ) * (19/216 : ℝ) = (1/8 : ℝ)

private theorem check53 : claim53 := by
  unfold claim53
  norm_num

def claim54 : Prop :=
  (1 : ℝ) * (1/27 : ℝ) = (1/27 : ℝ) ∧
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ) ∧
  (1 : ℝ) * (3 : ℝ) ≤ (3 : ℝ) ∧
  (-1 : ℝ) * (3 : ℝ) ≤ (-3 : ℝ) ∧
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ) ∧
  (1 : ℝ) * (64/125 : ℝ) ≤ (64/125 : ℝ) ∧
  (-1 : ℝ) * (64/125 : ℝ) ≤ (-64/125 : ℝ) ∧
  (1 : ℝ) * (8/27 : ℝ) ≤ (8/27 : ℝ) ∧
  (-1 : ℝ) * (8/27 : ℝ) ≤ (-8/27 : ℝ) ∧
  (1 : ℝ) * (1/8 : ℝ) ≤ (1/8 : ℝ)

private theorem check54 : claim54 := by
  unfold claim54
  norm_num

def claim55 : Prop :=
  (-1 : ℝ) * (1/8 : ℝ) ≤ (-1/8 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) ≤ (1/27 : ℝ) ∧
  (-1 : ℝ) * (1/27 : ℝ) ≤ (-1/27 : ℝ)

private theorem check55 : claim55 := by
  unfold claim55
  norm_num

def claim56 : Prop :=
  0 ≤ (1/27 : ℝ) ∧
  0 ≤ (36667/138375 : ℝ) ∧
  0 ≤ (2341/4500 : ℝ) ∧
  0 ≤ (320213/2490750 : ℝ) ∧
  0 ≤ (13142/9225 : ℝ) ∧
  0 ≤ (686551/4981500 : ℝ) ∧
  0 ≤ (61936/138375 : ℝ) ∧
  0 ≤ (94912/1245375 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) + (1/4 : ℝ) * (36667/138375 : ℝ) + (1/2 : ℝ) * (2341/4500 : ℝ) + (1 : ℝ) * (320213/2490750 : ℝ) + (1/8 : ℝ) * (13142/9225 : ℝ) + (3/2 : ℝ) * (686551/4981500 : ℝ) + (1/16 : ℝ) * (61936/138375 : ℝ) + (5/4 : ℝ) * (94912/1245375 : ℝ) = (1 : ℝ) ∧
  (1 : ℝ) * (36667/138375 : ℝ) + (1 : ℝ) * (2341/4500 : ℝ) + (1 : ℝ) * (320213/2490750 : ℝ) + (1 : ℝ) * (13142/9225 : ℝ) + (1 : ℝ) * (686551/4981500 : ℝ) + (1 : ℝ) * (61936/138375 : ℝ) + (1 : ℝ) * (94912/1245375 : ℝ) = (3 : ℝ) ∧
  (1/3 : ℝ) * (36667/138375 : ℝ) + (1/3 : ℝ) * (2341/4500 : ℝ) + (1/3 : ℝ) * (320213/2490750 : ℝ) + (1/3 : ℝ) * (13142/9225 : ℝ) + (1/3 : ℝ) * (686551/4981500 : ℝ) + (1/3 : ℝ) * (61936/138375 : ℝ) + (1/3 : ℝ) * (94912/1245375 : ℝ) = (1 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) + (1/4 : ℝ) * (2341/4500 : ℝ) + (3/4 : ℝ) * (320213/2490750 : ℝ) + (5/4 : ℝ) * (686551/4981500 : ℝ) + (1 : ℝ) * (94912/1245375 : ℝ) = (64/125 : ℝ)

private theorem check56 : claim56 := by
  unfold claim56
  norm_num

def claim57 : Prop :=
  (1 : ℝ) * (1/27 : ℝ) + (1/2 : ℝ) * (320213/2490750 : ℝ) + (1 : ℝ) * (686551/4981500 : ℝ) + (3/4 : ℝ) * (94912/1245375 : ℝ) = (8/27 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) + (1/2 : ℝ) * (686551/4981500 : ℝ) + (1/4 : ℝ) * (94912/1245375 : ℝ) = (1/8 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) = (1/27 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) + (11/192 : ℝ) * (36667/138375 : ℝ) + (5/24 : ℝ) * (2341/4500 : ℝ) + (2/3 : ℝ) * (320213/2490750 : ℝ) + (23/1536 : ℝ) * (13142/9225 : ℝ) + (7/6 : ℝ) * (686551/4981500 : ℝ) + (47/12288 : ℝ) * (61936/138375 : ℝ) + (11/12 : ℝ) * (94912/1245375 : ℝ) = (1/2 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) + (23/768 : ℝ) * (36667/138375 : ℝ) + (11/96 : ℝ) * (2341/4500 : ℝ) + (5/12 : ℝ) * (320213/2490750 : ℝ) + (47/6144 : ℝ) * (13142/9225 : ℝ) + (27/32 : ℝ) * (686551/4981500 : ℝ) + (95/49152 : ℝ) * (61936/138375 : ℝ) + (475/768 : ℝ) * (94912/1245375 : ℝ) = (1/3 : ℝ) ∧
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ) ∧
  (1 : ℝ) * (3 : ℝ) ≤ (3 : ℝ) ∧
  (-1 : ℝ) * (3 : ℝ) ≤ (-3 : ℝ) ∧
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ) ∧
  (1 : ℝ) * (64/125 : ℝ) ≤ (64/125 : ℝ)

private theorem check57 : claim57 := by
  unfold claim57
  norm_num

def claim58 : Prop :=
  (-1 : ℝ) * (64/125 : ℝ) ≤ (-64/125 : ℝ) ∧
  (1 : ℝ) * (8/27 : ℝ) ≤ (8/27 : ℝ) ∧
  (-1 : ℝ) * (8/27 : ℝ) ≤ (-8/27 : ℝ) ∧
  (1 : ℝ) * (1/8 : ℝ) ≤ (1/8 : ℝ) ∧
  (-1 : ℝ) * (1/8 : ℝ) ≤ (-1/8 : ℝ) ∧
  (1 : ℝ) * (1/27 : ℝ) ≤ (1/27 : ℝ) ∧
  (-1 : ℝ) * (1/27 : ℝ) ≤ (-1/27 : ℝ) ∧
  (1 : ℝ) * (1/2 : ℝ) ≤ (1/2 : ℝ) ∧
  (-1 : ℝ) * (1/2 : ℝ) ≤ (-1/2 : ℝ) ∧
  (1 : ℝ) * (1/3 : ℝ) ≤ (1/3 : ℝ) ∧
  (-1 : ℝ) * (1/3 : ℝ) ≤ (-1/3 : ℝ)

private theorem check58 : claim58 := by
  unfold claim58
  norm_num

def claim59 : Prop :=
  (1 : ℝ)*(1 : ℝ)*(3*(1 : ℝ)/(1 : ℝ)) = (3 : ℝ) ∧ ((3 : ℝ) ≤ (3 : ℝ) - (0 : ℝ) ∧ (3 : ℝ) - (0 : ℝ) ≤ (3 : ℝ))

private theorem check59 : claim59 := by
  unfold claim59
  norm_num

def claim60 : Prop :=
  (1 : ℝ)*(1 : ℝ)*(1*(1 : ℝ)/(1 : ℝ)) = (1 : ℝ) ∧ ((1 : ℝ) ≤ (1 : ℝ) - (0 : ℝ) ∧ (1 : ℝ) - (0 : ℝ) ≤ (1 : ℝ))

private theorem check60 : claim60 := by
  unfold claim60
  norm_num

def claim61 : Prop :=
  (1 : ℝ)*(1 : ℝ)*(1/(1+(1/4 : ℝ)*(1 : ℝ)/(1 : ℝ)))^3 = (64/125 : ℝ) ∧ ((64/125 : ℝ) ≤ (64/125 : ℝ) - (0 : ℝ) ∧ (64/125 : ℝ) - (0 : ℝ) ≤ (64/125 : ℝ))

private theorem check61 : claim61 := by
  unfold claim61
  norm_num

def claim62 : Prop :=
  (1 : ℝ)*(1 : ℝ)*(1/(1+(1/2 : ℝ)*(1 : ℝ)/(1 : ℝ)))^3 = (8/27 : ℝ) ∧ ((8/27 : ℝ) ≤ (8/27 : ℝ) - (0 : ℝ) ∧ (8/27 : ℝ) - (0 : ℝ) ≤ (8/27 : ℝ))

private theorem check62 : claim62 := by
  unfold claim62
  norm_num

def claim63 : Prop :=
  (1 : ℝ)*(1 : ℝ)*(1/(1+(1 : ℝ)*(1 : ℝ)/(1 : ℝ)))^3 = (1/8 : ℝ) ∧ ((1/8 : ℝ) ≤ (1/8 : ℝ) - (0 : ℝ) ∧ (1/8 : ℝ) - (0 : ℝ) ≤ (1/8 : ℝ))

private theorem check63 : claim63 := by
  unfold claim63
  norm_num

def claim64 : Prop :=
  (1 : ℝ)*(1 : ℝ)*(1/(1+(2 : ℝ)*(1 : ℝ)/(1 : ℝ)))^3 = (1/27 : ℝ) ∧ ((1/27 : ℝ) ≤ (1/27 : ℝ) - (0 : ℝ) ∧ (1/27 : ℝ) - (0 : ℝ) ≤ (1/27 : ℝ))

private theorem check64 : claim64 := by
  unfold claim64
  norm_num

def claim65 : Prop :=
  (1 : ℝ)*(1 : ℝ)*(1/(1+(1 : ℝ)*(1 : ℝ)/(1 : ℝ)))^1 = (1/2 : ℝ) ∧ ((1/2 : ℝ) ≤ (1/2 : ℝ) - (0 : ℝ) ∧ (1/2 : ℝ) - (0 : ℝ) ≤ (1/2 : ℝ))

private theorem check65 : claim65 := by
  unfold claim65
  norm_num

def claim66 : Prop :=
  (1 : ℝ)*(1 : ℝ)*(1/(1+(2 : ℝ)*(1 : ℝ)/(1 : ℝ)))^1 = (1/3 : ℝ) ∧ ((1/3 : ℝ) ≤ (1/3 : ℝ) - (0 : ℝ) ∧ (1/3 : ℝ) - (0 : ℝ) ≤ (1/3 : ℝ))

private theorem check66 : claim66 := by
  unfold claim66
  norm_num

theorem constraints : ((((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ claim7))) ∧ (((claim8 ∧ claim9) ∧ (claim10 ∧ claim11)) ∧ ((claim12 ∧ claim13) ∧ (claim14 ∧ claim15)))) ∧ ((((claim16 ∧ claim17) ∧ (claim18 ∧ claim19)) ∧ ((claim20 ∧ claim21) ∧ (claim22 ∧ claim23))) ∧ (((claim24 ∧ claim25) ∧ (claim26 ∧ claim27)) ∧ ((claim28 ∧ claim29) ∧ (claim30 ∧ (claim31 ∧ claim32)))))) ∧ (((((claim33 ∧ claim34) ∧ (claim35 ∧ claim36)) ∧ ((claim37 ∧ claim38) ∧ (claim39 ∧ claim40))) ∧ (((claim41 ∧ claim42) ∧ (claim43 ∧ claim44)) ∧ ((claim45 ∧ claim46) ∧ (claim47 ∧ (claim48 ∧ claim49))))) ∧ ((((claim50 ∧ claim51) ∧ (claim52 ∧ claim53)) ∧ ((claim54 ∧ claim55) ∧ (claim56 ∧ claim57))) ∧ (((claim58 ∧ claim59) ∧ (claim60 ∧ claim61)) ∧ ((claim62 ∧ claim63) ∧ (claim64 ∧ (claim65 ∧ claim66))))))) :=
  ⟨⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, check7⟩⟩⟩, ⟨⟨⟨check8, check9⟩, ⟨check10, check11⟩⟩, ⟨⟨check12, check13⟩, ⟨check14, check15⟩⟩⟩⟩, ⟨⟨⟨⟨check16, check17⟩, ⟨check18, check19⟩⟩, ⟨⟨check20, check21⟩, ⟨check22, check23⟩⟩⟩, ⟨⟨⟨check24, check25⟩, ⟨check26, check27⟩⟩, ⟨⟨check28, check29⟩, ⟨check30, ⟨check31, check32⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check33, check34⟩, ⟨check35, check36⟩⟩, ⟨⟨check37, check38⟩, ⟨check39, check40⟩⟩⟩, ⟨⟨⟨check41, check42⟩, ⟨check43, check44⟩⟩, ⟨⟨check45, check46⟩, ⟨check47, ⟨check48, check49⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check50, check51⟩, ⟨check52, check53⟩⟩, ⟨⟨check54, check55⟩, ⟨check56, check57⟩⟩⟩, ⟨⟨⟨check58, check59⟩, ⟨check60, check61⟩⟩, ⟨⟨check62, check63⟩, ⟨check64, ⟨check65, check66⟩⟩⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
