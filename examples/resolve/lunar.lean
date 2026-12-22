-- Compiled extremal inequalities and attaining points for the prior and chosen plans.
-- Translation to rows and coverage of other portfolios are checked in Python.
import PhysicsCAS.Resolve

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1 : ℝ) * z0 + (-1/4 : ℝ) * z1 + (0 : ℝ) = (0 : ℝ) + (-50/89 : ℝ) * ((-89/50 : ℝ) * z0 + (89/200 : ℝ) * z1 + (1 : ℝ) * z2 + (0 : ℝ)) + (50/89 : ℝ) * ((1 : ℝ) * z2 + (0 : ℝ))

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2
  ring

def claim1 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1 : ℝ) * z1 + (0 : ℝ) = (0 : ℝ) + (1 : ℝ) * ((1 : ℝ) * z1 + (0 : ℝ))

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 z2
  ring

def claim2 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1 : ℝ) * z2 + (0 : ℝ) = (0 : ℝ) + (1 : ℝ) * ((1 : ℝ) * z2 + (0 : ℝ))

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 z1 z2
  ring

def claim3 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1 : ℝ) * z0 + (0 : ℝ) = (0 : ℝ) + (1/4 : ℝ) * ((1 : ℝ) * z1 + (0 : ℝ)) + (-50/89 : ℝ) * ((-89/50 : ℝ) * z0 + (89/200 : ℝ) * z1 + (1 : ℝ) * z2 + (0 : ℝ)) + (50/89 : ℝ) * ((1 : ℝ) * z2 + (0 : ℝ))

private theorem check3 : claim3 := by
  unfold claim3
  intro z0 z1 z2
  ring

def claim4 : Prop :=
  ∀ z0 z1 z2 : ℝ, (4 : ℝ) * z0 + (-1 : ℝ) * z1 + (0 : ℝ) = (0 : ℝ) + (-200/89 : ℝ) * ((-89/50 : ℝ) * z0 + (89/200 : ℝ) * z1 + (1 : ℝ) * z2 + (0 : ℝ)) + (200/89 : ℝ) * ((1 : ℝ) * z2 + (0 : ℝ))

private theorem check4 : claim4 := by
  unfold claim4
  intro z0 z1 z2
  ring

def claim5 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z2 ≤ (2/5 : ℝ) →
  (-1 : ℝ) * z2 ≤ (2/5 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  intro z0 z1 z2 h0
  linear_combination (1 : ℝ) * h0

def claim6 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1 : ℝ) * z2 ≤ (12/5 : ℝ) →
  (1 : ℝ) * z2 ≤ (12/5 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  intro z0 z1 z2 h0
  linear_combination (1 : ℝ) * h0

def claim7 : Prop :=
  ∀ z0 z1 z2 : ℝ, (0 : ℝ) + (0 : ℝ) = (0 : ℝ) + (1 : ℝ) * ((1 : ℝ) * z2 + (0 : ℝ)) + (-1 : ℝ) * ((1 : ℝ) * z2 + (0 : ℝ))

private theorem check7 : claim7 := by
  unfold claim7
  intro z0 z1 z2
  ring

def claim8 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1 : ℝ) * z5 ≤ (0 : ℝ) →
  (-1 : ℝ) * z2 + (1 : ℝ) * z5 ≤ (7/250 : ℝ) →
  (-1 : ℝ) * z2 ≤ (7/250 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  intro z0 z1 z2 z3 z4 z5 h0 h1
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h1

def claim9 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1 : ℝ) * z5 ≤ (0 : ℝ) →
  (1 : ℝ) * z2 + (-1 : ℝ) * z5 ≤ (7/250 : ℝ) →
  (1 : ℝ) * z2 ≤ (7/250 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  intro z0 z1 z2 z3 z4 z5 h0 h1
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h1

def claim10 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-89/50 : ℝ) * z0 + (89/200 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (3/100 : ℝ) →
  (-1 : ℝ) * z2 ≤ (2/5 : ℝ) →
  (-1 : ℝ) * z1 ≤ (1/50 : ℝ) →
  (-1 : ℝ) * z0 ≤ (4389/17800 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  intro z0 z1 z2 h0 h1 h2
  linear_combination (50/89 : ℝ) * h0 + (50/89 : ℝ) * h1 + (1/4 : ℝ) * h2

def claim11 : Prop :=
  ∀ z0 z1 z2 : ℝ, (89/50 : ℝ) * z0 + (-89/200 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (9/20 : ℝ) →
  (1 : ℝ) * z2 ≤ (12/5 : ℝ) →
  (1 : ℝ) * z1 ≤ (11/25 : ℝ) →
  (1 : ℝ) * z0 ≤ (15229/8900 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  intro z0 z1 z2 h0 h1 h2
  linear_combination (50/89 : ℝ) * h0 + (50/89 : ℝ) * h1 + (1/4 : ℝ) * h2

def claim12 : Prop :=
  ∀ z0 z1 z2 : ℝ, (0 : ℝ) + (0 : ℝ) = (0 : ℝ) + (-1 : ℝ) * ((-89/50 : ℝ) * z0 + (89/200 : ℝ) * z1 + (1 : ℝ) * z2 + (0 : ℝ)) + (1 : ℝ) * ((-89/50 : ℝ) * z0 + (89/200 : ℝ) * z1 + (1 : ℝ) * z2 + (0 : ℝ))

private theorem check12 : claim12 := by
  unfold claim12
  intro z0 z1 z2
  ring

def claim13 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-89/50 : ℝ) * z0 + (89/200 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (3/100 : ℝ) →
  (-1 : ℝ) * z2 ≤ (2/5 : ℝ) →
  (-1 : ℝ) * z1 ≤ (1/50 : ℝ) →
  (-1 : ℝ) * z0 ≤ (4389/17800 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (50/89 : ℝ) * h0 + (50/89 : ℝ) * h1 + (1/4 : ℝ) * h2

def claim14 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1 : ℝ) * z1 ≤ (11/25 : ℝ) →
  (-1 : ℝ) * z4 ≤ (1/50 : ℝ) →
  (1 : ℝ) * z3 ≤ (0 : ℝ) →
  (89/50 : ℝ) * z0 + (-89/200 : ℝ) * z1 + (-1 : ℝ) * z2 + (-89/50 : ℝ) * z3 + (89/200 : ℝ) * z4 + (1 : ℝ) * z5 ≤ (6/125 : ℝ) →
  (1 : ℝ) * z2 + (-1 : ℝ) * z5 ≤ (7/25 : ℝ) →
  (1 : ℝ) * z0 ≤ (5327/17800 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2 h3 h4
  linear_combination (1/4 : ℝ) * h0 + (1/4 : ℝ) * h1 + (1 : ℝ) * h2 + (50/89 : ℝ) * h3 + (50/89 : ℝ) * h4

def claim15 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-89/50 : ℝ) * z0 + (89/200 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (3/100 : ℝ) →
  (-1 : ℝ) * z2 ≤ (2/5 : ℝ) →
  (-4 : ℝ) * z0 + (1 : ℝ) * z1 ≤ (86/89 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  intro z0 z1 z2 h0 h1
  linear_combination (200/89 : ℝ) * h0 + (200/89 : ℝ) * h1

def claim16 : Prop :=
  ∀ z0 z1 z2 : ℝ, (89/50 : ℝ) * z0 + (-89/200 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (9/20 : ℝ) →
  (1 : ℝ) * z2 ≤ (12/5 : ℝ) →
  (4 : ℝ) * z0 + (-1 : ℝ) * z1 ≤ (570/89 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  intro z0 z1 z2 h0 h1
  linear_combination (200/89 : ℝ) * h0 + (200/89 : ℝ) * h1

def claim17 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-4 : ℝ) * z3 + (1 : ℝ) * z4 ≤ (0 : ℝ) →
  (-89/50 : ℝ) * z0 + (89/200 : ℝ) * z1 + (1 : ℝ) * z2 + (89/50 : ℝ) * z3 + (-89/200 : ℝ) * z4 + (-1 : ℝ) * z5 ≤ (6/125 : ℝ) →
  (-1 : ℝ) * z2 + (1 : ℝ) * z5 ≤ (7/25 : ℝ) →
  (-4 : ℝ) * z0 + (1 : ℝ) * z1 ≤ (328/445 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (1 : ℝ) * h0 + (200/89 : ℝ) * h1 + (200/89 : ℝ) * h2

def claim18 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (4 : ℝ) * z3 + (-1 : ℝ) * z4 ≤ (0 : ℝ) →
  (89/50 : ℝ) * z0 + (-89/200 : ℝ) * z1 + (-1 : ℝ) * z2 + (-89/50 : ℝ) * z3 + (89/200 : ℝ) * z4 + (1 : ℝ) * z5 ≤ (6/125 : ℝ) →
  (1 : ℝ) * z2 + (-1 : ℝ) * z5 ≤ (7/25 : ℝ) →
  (4 : ℝ) * z0 + (-1 : ℝ) * z1 ≤ (328/445 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (1 : ℝ) * h0 + (200/89 : ℝ) * h1 + (200/89 : ℝ) * h2

def claim19 : Prop :=
  ((-9/20 : ℝ) ≤ (-89/50 : ℝ) * (26069/35600 : ℝ) + (89/200 : ℝ) * (21/100 : ℝ) + (1 : ℝ) * (1 : ℝ) ∧ (-89/50 : ℝ) * (26069/35600 : ℝ) + (89/200 : ℝ) * (21/100 : ℝ) + (1 : ℝ) * (1 : ℝ) ≤ (3/100 : ℝ)) ∧
  ((-2/5 : ℝ) ≤ (1 : ℝ) * (1 : ℝ) ∧ (1 : ℝ) * (1 : ℝ) ≤ (12/5 : ℝ)) ∧
  ((-1/50 : ℝ) ≤ (1 : ℝ) * (21/100 : ℝ) ∧ (1 : ℝ) * (21/100 : ℝ) ≤ (11/25 : ℝ)) ∧
  (0 < (1 : ℝ))

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  ((-9/20 : ℝ) ≤ (1 : ℝ) * (-2/5 : ℝ) ∧ (1 : ℝ) * (-2/5 : ℝ) ≤ (3/100 : ℝ)) ∧
  ((-2/5 : ℝ) ≤ (1 : ℝ) * (-2/5 : ℝ) ∧ (1 : ℝ) * (-2/5 : ℝ) ≤ (12/5 : ℝ)) ∧
  ((-1/50 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (11/25 : ℝ)) ∧
  ((-1 : ℝ) * (-2/5 : ℝ) = (2/5 : ℝ))

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  ((-9/20 : ℝ) ≤ (-89/50 : ℝ) * (237/178 : ℝ) + (1 : ℝ) * (12/5 : ℝ) ∧ (-89/50 : ℝ) * (237/178 : ℝ) + (1 : ℝ) * (12/5 : ℝ) ≤ (3/100 : ℝ)) ∧
  ((-2/5 : ℝ) ≤ (1 : ℝ) * (12/5 : ℝ) ∧ (1 : ℝ) * (12/5 : ℝ) ≤ (12/5 : ℝ)) ∧
  ((1 : ℝ) * (12/5 : ℝ) = (12/5 : ℝ)) ∧
  ((-9/20 : ℝ) ≤ (-89/50 : ℝ) * (237/1246 : ℝ) ∧ (-89/50 : ℝ) * (237/1246 : ℝ) ≤ (3/100 : ℝ))

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  ((-2/5 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (12/5 : ℝ)) ∧
  ((0 : ℝ) = (0 : ℝ)) ∧
  ((-9/20 : ℝ) ≤ (1 : ℝ) * (-7/250 : ℝ) ∧ (1 : ℝ) * (-7/250 : ℝ) ≤ (3/100 : ℝ)) ∧
  ((-2/5 : ℝ) ≤ (1 : ℝ) * (-7/250 : ℝ) ∧ (1 : ℝ) * (-7/250 : ℝ) ≤ (12/5 : ℝ))

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  ((-9/20 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (3/100 : ℝ)) ∧
  ((-7/250 : ℝ) ≤ (1 : ℝ) * (-7/250 : ℝ) ∧ (1 : ℝ) * (-7/250 : ℝ) ≤ (7/250 : ℝ)) ∧
  ((-1 : ℝ) * (-7/250 : ℝ) = (7/250 : ℝ)) ∧
  ((-9/20 : ℝ) ≤ (1 : ℝ) * (7/250 : ℝ) ∧ (1 : ℝ) * (7/250 : ℝ) ≤ (3/100 : ℝ))

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  ((-2/5 : ℝ) ≤ (1 : ℝ) * (7/250 : ℝ) ∧ (1 : ℝ) * (7/250 : ℝ) ≤ (12/5 : ℝ)) ∧
  ((-7/250 : ℝ) ≤ (1 : ℝ) * (7/250 : ℝ) ∧ (1 : ℝ) * (7/250 : ℝ) ≤ (7/250 : ℝ)) ∧
  ((1 : ℝ) * (7/250 : ℝ) = (7/250 : ℝ)) ∧
  ((-9/20 : ℝ) ≤ (-89/50 : ℝ) * (-4389/17800 : ℝ) + (89/200 : ℝ) * (-1/50 : ℝ) + (1 : ℝ) * (-2/5 : ℝ) ∧ (-89/50 : ℝ) * (-4389/17800 : ℝ) + (89/200 : ℝ) * (-1/50 : ℝ) + (1 : ℝ) * (-2/5 : ℝ) ≤ (3/100 : ℝ))

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  ((-1/50 : ℝ) ≤ (1 : ℝ) * (-1/50 : ℝ) ∧ (1 : ℝ) * (-1/50 : ℝ) ≤ (11/25 : ℝ)) ∧
  ((-1 : ℝ) * (-4389/17800 : ℝ) = (4389/17800 : ℝ)) ∧
  ((-9/20 : ℝ) ≤ (-89/50 : ℝ) * (15229/8900 : ℝ) + (89/200 : ℝ) * (11/25 : ℝ) + (1 : ℝ) * (12/5 : ℝ) ∧ (-89/50 : ℝ) * (15229/8900 : ℝ) + (89/200 : ℝ) * (11/25 : ℝ) + (1 : ℝ) * (12/5 : ℝ) ≤ (3/100 : ℝ)) ∧
  ((-1/50 : ℝ) ≤ (1 : ℝ) * (11/25 : ℝ) ∧ (1 : ℝ) * (11/25 : ℝ) ≤ (11/25 : ℝ))

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  ((1 : ℝ) * (15229/8900 : ℝ) = (15229/8900 : ℝ)) ∧
  ((-9/20 : ℝ) ≤ (89/200 : ℝ) * (1322/34847 : ℝ) + (1 : ℝ) * (-8248/174235 : ℝ) ∧ (89/200 : ℝ) * (1322/34847 : ℝ) + (1 : ℝ) * (-8248/174235 : ℝ) ≤ (3/100 : ℝ)) ∧
  ((-2/5 : ℝ) ≤ (1 : ℝ) * (-8248/174235 : ℝ) ∧ (1 : ℝ) * (-8248/174235 : ℝ) ≤ (12/5 : ℝ)) ∧
  ((-1/50 : ℝ) ≤ (1 : ℝ) * (1322/34847 : ℝ) ∧ (1 : ℝ) * (1322/34847 : ℝ) ≤ (11/25 : ℝ))

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

def claim27 : Prop :=
  ((-9/20 : ℝ) ≤ (89/200 : ℝ) * (102/445 : ℝ) + (1 : ℝ) * (-3/25 : ℝ) ∧ (89/200 : ℝ) * (102/445 : ℝ) + (1 : ℝ) * (-3/25 : ℝ) ≤ (3/100 : ℝ)) ∧
  ((-2/5 : ℝ) ≤ (1 : ℝ) * (-3/25 : ℝ) ∧ (1 : ℝ) * (-3/25 : ℝ) ≤ (12/5 : ℝ)) ∧
  ((-1/50 : ℝ) ≤ (1 : ℝ) * (102/445 : ℝ) ∧ (1 : ℝ) * (102/445 : ℝ) ≤ (11/25 : ℝ)) ∧
  ((-6/125 : ℝ) ≤ (-89/50 : ℝ) * (-4389/17800 : ℝ) + (89/200 : ℝ) * (-1/50 : ℝ) + (1 : ℝ) * (-2/5 : ℝ) + (-89/200 : ℝ) * (102/445 : ℝ) + (-1 : ℝ) * (-3/25 : ℝ) ∧ (-89/50 : ℝ) * (-4389/17800 : ℝ) + (89/200 : ℝ) * (-1/50 : ℝ) + (1 : ℝ) * (-2/5 : ℝ) + (-89/200 : ℝ) * (102/445 : ℝ) + (-1 : ℝ) * (-3/25 : ℝ) ≤ (6/125 : ℝ))

private theorem check27 : claim27 := by
  unfold claim27
  norm_num

def claim28 : Prop :=
  ((-7/25 : ℝ) ≤ (1 : ℝ) * (-2/5 : ℝ) + (-1 : ℝ) * (-3/25 : ℝ) ∧ (1 : ℝ) * (-2/5 : ℝ) + (-1 : ℝ) * (-3/25 : ℝ) ≤ (7/25 : ℝ)) ∧
  ((-9/20 : ℝ) ≤ (-89/50 : ℝ) * (5327/17800 : ℝ) + (89/200 : ℝ) * (11/25 : ℝ) + (1 : ℝ) * (7/25 : ℝ) ∧ (-89/50 : ℝ) * (5327/17800 : ℝ) + (89/200 : ℝ) * (11/25 : ℝ) + (1 : ℝ) * (7/25 : ℝ) ≤ (3/100 : ℝ)) ∧
  ((-2/5 : ℝ) ≤ (1 : ℝ) * (7/25 : ℝ) ∧ (1 : ℝ) * (7/25 : ℝ) ≤ (12/5 : ℝ)) ∧
  ((-9/20 : ℝ) ≤ (89/200 : ℝ) * (-1/50 : ℝ) ∧ (89/200 : ℝ) * (-1/50 : ℝ) ≤ (3/100 : ℝ))

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  ((-6/125 : ℝ) ≤ (-89/50 : ℝ) * (5327/17800 : ℝ) + (89/200 : ℝ) * (11/25 : ℝ) + (1 : ℝ) * (7/25 : ℝ) + (-89/200 : ℝ) * (-1/50 : ℝ) ∧ (-89/50 : ℝ) * (5327/17800 : ℝ) + (89/200 : ℝ) * (11/25 : ℝ) + (1 : ℝ) * (7/25 : ℝ) + (-89/200 : ℝ) * (-1/50 : ℝ) ≤ (6/125 : ℝ)) ∧
  ((-7/25 : ℝ) ≤ (1 : ℝ) * (7/25 : ℝ) ∧ (1 : ℝ) * (7/25 : ℝ) ≤ (7/25 : ℝ)) ∧
  ((1 : ℝ) * (5327/17800 : ℝ) = (5327/17800 : ℝ)) ∧
  ((-9/20 : ℝ) ≤ (-89/50 : ℝ) * (-1171/8900 : ℝ) + (89/200 : ℝ) * (11/25 : ℝ) + (1 : ℝ) * (-2/5 : ℝ) ∧ (-89/50 : ℝ) * (-1171/8900 : ℝ) + (89/200 : ℝ) * (11/25 : ℝ) + (1 : ℝ) * (-2/5 : ℝ) ≤ (3/100 : ℝ))

private theorem check29 : claim29 := by
  unfold claim29
  norm_num

def claim30 : Prop :=
  ((-4 : ℝ) * (-1171/8900 : ℝ) + (1 : ℝ) * (11/25 : ℝ) = (86/89 : ℝ)) ∧
  ((-9/20 : ℝ) ≤ (-89/50 : ℝ) * (285/178 : ℝ) + (1 : ℝ) * (12/5 : ℝ) ∧ (-89/50 : ℝ) * (285/178 : ℝ) + (1 : ℝ) * (12/5 : ℝ) ≤ (3/100 : ℝ)) ∧
  ((4 : ℝ) * (285/178 : ℝ) = (570/89 : ℝ)) ∧
  ((-9/20 : ℝ) ≤ (-89/50 : ℝ) * (627/6560 : ℝ) + (89/200 : ℝ) * (627/1640 : ℝ) + (1 : ℝ) * (-27/820 : ℝ) ∧ (-89/50 : ℝ) * (627/6560 : ℝ) + (89/200 : ℝ) * (627/1640 : ℝ) + (1 : ℝ) * (-27/820 : ℝ) ≤ (3/100 : ℝ))

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  ((-2/5 : ℝ) ≤ (1 : ℝ) * (-27/820 : ℝ) ∧ (1 : ℝ) * (-27/820 : ℝ) ≤ (12/5 : ℝ)) ∧
  ((-1/50 : ℝ) ≤ (1 : ℝ) * (627/1640 : ℝ) ∧ (1 : ℝ) * (627/1640 : ℝ) ≤ (11/25 : ℝ)) ∧
  ((4 : ℝ) * (627/6560 : ℝ) + (-1 : ℝ) * (627/1640 : ℝ) = (0 : ℝ)) ∧
  ((-9/20 : ℝ) ≤ (-89/50 : ℝ) * (-661/8900 : ℝ) + (89/200 : ℝ) * (11/25 : ℝ) + (1 : ℝ) * (-149/500 : ℝ) ∧ (-89/50 : ℝ) * (-661/8900 : ℝ) + (89/200 : ℝ) * (11/25 : ℝ) + (1 : ℝ) * (-149/500 : ℝ) ≤ (3/100 : ℝ))

private theorem check31 : claim31 := by
  unfold claim31
  norm_num

def claim32 : Prop :=
  ((-2/5 : ℝ) ≤ (1 : ℝ) * (-149/500 : ℝ) ∧ (1 : ℝ) * (-149/500 : ℝ) ≤ (12/5 : ℝ)) ∧
  ((-9/20 : ℝ) ≤ (1 : ℝ) * (-9/500 : ℝ) ∧ (1 : ℝ) * (-9/500 : ℝ) ≤ (3/100 : ℝ)) ∧
  ((-2/5 : ℝ) ≤ (1 : ℝ) * (-9/500 : ℝ) ∧ (1 : ℝ) * (-9/500 : ℝ) ≤ (12/5 : ℝ)) ∧
  ((-6/125 : ℝ) ≤ (-89/50 : ℝ) * (-661/8900 : ℝ) + (89/200 : ℝ) * (11/25 : ℝ) + (1 : ℝ) * (-149/500 : ℝ) + (-1 : ℝ) * (-9/500 : ℝ) ∧ (-89/50 : ℝ) * (-661/8900 : ℝ) + (89/200 : ℝ) * (11/25 : ℝ) + (1 : ℝ) * (-149/500 : ℝ) + (-1 : ℝ) * (-9/500 : ℝ) ≤ (6/125 : ℝ))

private theorem check32 : claim32 := by
  unfold claim32
  norm_num

def claim33 : Prop :=
  ((-7/25 : ℝ) ≤ (1 : ℝ) * (-149/500 : ℝ) + (-1 : ℝ) * (-9/500 : ℝ) ∧ (1 : ℝ) * (-149/500 : ℝ) + (-1 : ℝ) * (-9/500 : ℝ) ≤ (7/25 : ℝ)) ∧
  ((-4 : ℝ) * (-661/8900 : ℝ) + (1 : ℝ) * (11/25 : ℝ) = (328/445 : ℝ)) ∧
  ((-9/20 : ℝ) ≤ (-89/50 : ℝ) * (82/445 : ℝ) + (1 : ℝ) * (7/25 : ℝ) ∧ (-89/50 : ℝ) * (82/445 : ℝ) + (1 : ℝ) * (7/25 : ℝ) ≤ (3/100 : ℝ)) ∧
  ((-6/125 : ℝ) ≤ (-89/50 : ℝ) * (82/445 : ℝ) + (1 : ℝ) * (7/25 : ℝ) ∧ (-89/50 : ℝ) * (82/445 : ℝ) + (1 : ℝ) * (7/25 : ℝ) ≤ (6/125 : ℝ))

private theorem check33 : claim33 := by
  unfold claim33
  norm_num

def claim34 : Prop :=
  ((4 : ℝ) * (82/445 : ℝ) = (328/445 : ℝ))

private theorem check34 : claim34 := by
  unfold claim34
  norm_num

theorem constraints : (((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ claim7))) ∧ (((claim8 ∧ claim9) ∧ (claim10 ∧ claim11)) ∧ ((claim12 ∧ claim13) ∧ (claim14 ∧ (claim15 ∧ claim16))))) ∧ ((((claim17 ∧ claim18) ∧ (claim19 ∧ claim20)) ∧ ((claim21 ∧ claim22) ∧ (claim23 ∧ (claim24 ∧ claim25)))) ∧ (((claim26 ∧ claim27) ∧ (claim28 ∧ claim29)) ∧ ((claim30 ∧ claim31) ∧ (claim32 ∧ (claim33 ∧ claim34)))))) :=
  ⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, check7⟩⟩⟩, ⟨⟨⟨check8, check9⟩, ⟨check10, check11⟩⟩, ⟨⟨check12, check13⟩, ⟨check14, ⟨check15, check16⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check17, check18⟩, ⟨check19, check20⟩⟩, ⟨⟨check21, check22⟩, ⟨check23, ⟨check24, check25⟩⟩⟩⟩, ⟨⟨⟨check26, check27⟩, ⟨check28, check29⟩⟩, ⟨⟨check30, check31⟩, ⟨check32, ⟨check33, check34⟩⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Resolve.common
#print axioms Resolve.ratio
#print axioms Resolve.indistinguishable
#print axioms Resolve.identify
#print axioms Resolve.conformal
#print axioms Resolve.invariant
#print axioms Resolve.universal
#print axioms Resolve.lunar
