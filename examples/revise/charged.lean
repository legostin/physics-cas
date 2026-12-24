-- Numeric LP certificates for response revisions and transfer.
-- Graph and matrix construction, branch coverage and support search are external.
import PhysicsCAS.Revise

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z0 + (1 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (-1 : ℝ) →
  (-2 : ℝ) * z0 + (4 : ℝ) * z1 ≤ (0 : ℝ) →
  (14/5 : ℝ) * z0 + (6/5 : ℝ) * z1 + (18/5 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1/5 : ℝ) * z0 + (-24/5 : ℝ) * z1 + (-27/5 : ℝ) * z2 ≤ (0 : ℝ) →
  (0 : ℝ) ≤ (-30/73 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 h0 h1 h2 h3
  linear_combination (30/73 : ℝ) * h0 + (8/73 : ℝ) * h1 + (53/219 : ℝ) * h2 + (52/219 : ℝ) * h3

def claim1 : Prop :=
  (-30/73 : ℝ) < 0

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z0 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (1 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (-1 : ℝ) →
  (52/25 : ℝ) * z0 + (223/25 : ℝ) * z1 + (279/25 : ℝ) * z2 ≤ (0 : ℝ) →
  (2 : ℝ) * z0 + (-4 : ℝ) * z1 ≤ (0 : ℝ) →
  (0 : ℝ) ≤ (-558/907 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 z1 z2 h0 h1 h2 h3
  linear_combination (48/907 : ℝ) * h0 + (558/907 : ℝ) * h1 + (50/907 : ℝ) * h2 + (251/907 : ℝ) * h3

def claim3 : Prop :=
  (-558/907 : ℝ) < 0

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z0 + (-1 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (-1 : ℝ) →
  (-2 : ℝ) * z0 + (4 : ℝ) * z1 ≤ (0 : ℝ) →
  (14/5 : ℝ) * z0 + (6/5 : ℝ) * z1 + (18/5 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1/5 : ℝ) * z0 + (-24/5 : ℝ) * z1 + (-27/5 : ℝ) * z2 ≤ (0 : ℝ) →
  (0 : ℝ) ≤ (-30/127 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro z0 z1 z2 h0 h1 h2 h3
  linear_combination (30/127 : ℝ) * h0 + (32/127 : ℝ) * h1 + (107/381 : ℝ) * h2 + (88/381 : ℝ) * h3

def claim5 : Prop :=
  (-30/127 : ℝ) < 0

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (-1 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (-1 : ℝ) →
  (-2 : ℝ) * z0 + (4 : ℝ) * z1 ≤ (0 : ℝ) →
  (14/5 : ℝ) * z0 + (6/5 : ℝ) * z1 + (18/5 : ℝ) * z2 ≤ (0 : ℝ) →
  (0 : ℝ) ≤ (-34/73 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  intro z0 z1 z2 h0 h1 h2 h3
  linear_combination (20/73 : ℝ) * h0 + (34/73 : ℝ) * h1 + (4/73 : ℝ) * h2 + (15/73 : ℝ) * h3

def claim7 : Prop :=
  (-34/73 : ℝ) < 0

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-2 : ℝ) * z0 + (4 : ℝ) * z1 ≤ (-1 : ℝ) →
  (14/5 : ℝ) * z0 + (6/5 : ℝ) * z1 + (18/5 : ℝ) * z2 ≤ (-1/5 : ℝ) →
  (-1/5 : ℝ) * z0 + (-24/5 : ℝ) * z1 + (-27/5 : ℝ) * z2 ≤ (-1/5 : ℝ) →
  (0 : ℝ) ≤ (-15/61 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  intro z0 z1 z2 z3 h0 h1 h2 h3
  linear_combination (30/61 : ℝ) * h0 + (11/61 : ℝ) * h1 + (26/183 : ℝ) * h2 + (34/183 : ℝ) * h3

def claim9 : Prop :=
  (-15/61 : ℝ) < 0

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-52/25 : ℝ) * z0 + (-223/25 : ℝ) * z1 + (-279/25 : ℝ) * z2 ≤ (-1/10 : ℝ) →
  (-2 : ℝ) * z0 + (4 : ℝ) * z1 ≤ (-1 : ℝ) →
  (1/5 : ℝ) * z0 + (24/5 : ℝ) * z1 + (27/5 : ℝ) * z2 ≤ (1/5 : ℝ) →
  (27/5 : ℝ) * z0 + (23/5 : ℝ) * z1 + (54/5 : ℝ) * z2 ≤ (2/5 : ℝ) →
  (0 : ℝ) ≤ (-3/440 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  intro z0 z1 z2 z3 h0 h1 h2 h3
  linear_combination (15/44 : ℝ) * h0 + (5/44 : ℝ) * h1 + (17/44 : ℝ) * h2 + (7/44 : ℝ) * h3

def claim11 : Prop :=
  (-3/440 : ℝ) < 0

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-1 : ℝ) * z1 ≤ (0 : ℝ) →
  (-2 : ℝ) * z0 + (4 : ℝ) * z1 ≤ (-1 : ℝ) →
  (14/5 : ℝ) * z0 + (6/5 : ℝ) * z1 + (18/5 : ℝ) * z2 ≤ (-1/5 : ℝ) →
  (-1/5 : ℝ) * z0 + (-24/5 : ℝ) * z1 + (-27/5 : ℝ) * z2 ≤ (-1/5 : ℝ) →
  (0 : ℝ) ≤ (-5/19 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  intro z0 z1 z2 z3 h0 h1 h2 h3
  linear_combination (10/19 : ℝ) * h0 + (4/19 : ℝ) * h1 + (3/19 : ℝ) * h2 + (2/19 : ℝ) * h3

def claim13 : Prop :=
  (-5/19 : ℝ) < 0

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-1 : ℝ) * z0 ≤ (0 : ℝ) →
  (-2 : ℝ) * z0 + (4 : ℝ) * z1 ≤ (-1 : ℝ) →
  (14/5 : ℝ) * z0 + (6/5 : ℝ) * z1 + (18/5 : ℝ) * z2 ≤ (-1/5 : ℝ) →
  (-1/5 : ℝ) * z0 + (-24/5 : ℝ) * z1 + (-27/5 : ℝ) * z2 ≤ (-1/5 : ℝ) →
  (0 : ℝ) ≤ (-5/23 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  intro z0 z1 z2 z3 h0 h1 h2 h3
  linear_combination (10/23 : ℝ) * h0 + (3/23 : ℝ) * h1 + (6/23 : ℝ) * h2 + (4/23 : ℝ) * h3

def claim15 : Prop :=
  (-5/23 : ℝ) < 0

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-52/25 : ℝ) * z0 + (-223/25 : ℝ) * z1 + (-279/25 : ℝ) * z2 + (-1/10 : ℝ) * z3 + (1/5 : ℝ) * z4 ≤ (-1/10 : ℝ) →
  (-2 : ℝ) * z0 + (4 : ℝ) * z1 ≤ (-1 : ℝ) →
  (21/10 : ℝ) * z0 + (-11/10 : ℝ) * z1 + (6/5 : ℝ) * z2 + (-1/10 : ℝ) * z3 ≤ (1/10 : ℝ) →
  (14/5 : ℝ) * z0 + (6/5 : ℝ) * z1 + (18/5 : ℝ) * z2 + (1/5 : ℝ) * z3 ≤ (-1/5 : ℝ) →
  (27/5 : ℝ) * z0 + (23/5 : ℝ) * z1 + (54/5 : ℝ) * z2 + (-2/5 : ℝ) * z4 ≤ (2/5 : ℝ) →
  (0 : ℝ) ≤ (-1003/4580 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2 h3 h4 h5
  linear_combination (99/229 : ℝ) * h0 + (65/458 : ℝ) * h1 + (1003/4580 : ℝ) * h2 + (99/2290 : ℝ) * h3 + (106/1145 : ℝ) * h4 + (65/916 : ℝ) * h5

def claim17 : Prop :=
  (-1003/4580 : ℝ) < 0

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-52/25 : ℝ) * z0 + (-223/25 : ℝ) * z1 + (-279/25 : ℝ) * z2 + (-1/10 : ℝ) * z3 + (1/5 : ℝ) * z4 ≤ (-1/10 : ℝ) →
  (1 : ℝ) * z0 + (2 : ℝ) * z1 + (3 : ℝ) * z2 ≤ (0 : ℝ) →
  (-2 : ℝ) * z0 + (4 : ℝ) * z1 ≤ (-1 : ℝ) →
  (-21/10 : ℝ) * z0 + (11/10 : ℝ) * z1 + (-6/5 : ℝ) * z2 + (1/10 : ℝ) * z3 ≤ (-1/10 : ℝ) →
  (14/5 : ℝ) * z0 + (6/5 : ℝ) * z1 + (18/5 : ℝ) * z2 + (1/5 : ℝ) * z3 ≤ (-1/5 : ℝ) →
  (1/5 : ℝ) * z0 + (24/5 : ℝ) * z1 + (27/5 : ℝ) * z2 + (-1/5 : ℝ) * z4 ≤ (1/5 : ℝ) →
  (0 : ℝ) ≤ (-1/216 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2 h3 h4 h5
  linear_combination (25/108 : ℝ) * h0 + (41/108 : ℝ) * h1 + (1/216 : ℝ) * h2 + (2/27 : ℝ) * h3 + (17/216 : ℝ) * h4 + (25/108 : ℝ) * h5

def claim19 : Prop :=
  (-1/216 : ℝ) < 0

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1 : ℝ) * z1 ≤ (0 : ℝ) →
  (-52/25 : ℝ) * z0 + (-223/25 : ℝ) * z1 + (-279/25 : ℝ) * z2 + (-1/10 : ℝ) * z3 + (1/5 : ℝ) * z4 ≤ (-1/10 : ℝ) →
  (-2 : ℝ) * z0 + (4 : ℝ) * z1 ≤ (-1 : ℝ) →
  (21/10 : ℝ) * z0 + (-11/10 : ℝ) * z1 + (6/5 : ℝ) * z2 + (-1/10 : ℝ) * z3 ≤ (1/10 : ℝ) →
  (14/5 : ℝ) * z0 + (6/5 : ℝ) * z1 + (18/5 : ℝ) * z2 + (1/5 : ℝ) * z3 ≤ (-1/5 : ℝ) →
  (27/5 : ℝ) * z0 + (23/5 : ℝ) * z1 + (54/5 : ℝ) * z2 + (-2/5 : ℝ) * z4 ≤ (2/5 : ℝ) →
  (0 : ℝ) ≤ (-166/695 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2 h3 h4 h5
  linear_combination (66/139 : ℝ) * h0 + (10/139 : ℝ) * h1 + (166/695 : ℝ) * h2 + (66/695 : ℝ) * h3 + (58/695 : ℝ) * h4 + (5/139 : ℝ) * h5

def claim21 : Prop :=
  (-166/695 : ℝ) < 0

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1 : ℝ) * z0 ≤ (0 : ℝ) →
  (-52/25 : ℝ) * z0 + (-223/25 : ℝ) * z1 + (-279/25 : ℝ) * z2 + (-1/10 : ℝ) * z3 + (1/5 : ℝ) * z4 ≤ (-1/10 : ℝ) →
  (-2 : ℝ) * z0 + (4 : ℝ) * z1 ≤ (-1 : ℝ) →
  (21/10 : ℝ) * z0 + (-11/10 : ℝ) * z1 + (6/5 : ℝ) * z2 + (-1/10 : ℝ) * z3 ≤ (1/10 : ℝ) →
  (14/5 : ℝ) * z0 + (6/5 : ℝ) * z1 + (18/5 : ℝ) * z2 + (1/5 : ℝ) * z3 ≤ (-1/5 : ℝ) →
  (27/5 : ℝ) * z0 + (23/5 : ℝ) * z1 + (54/5 : ℝ) * z2 + (-2/5 : ℝ) * z4 ≤ (2/5 : ℝ) →
  (0 : ℝ) ≤ (-167/895 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2 h3 h4 h5
  linear_combination (66/179 : ℝ) * h0 + (20/179 : ℝ) * h1 + (167/895 : ℝ) * h2 + (132/895 : ℝ) * h3 + (116/895 : ℝ) * h4 + (10/179 : ℝ) * h5

def claim23 : Prop :=
  (-167/895 : ℝ) < 0

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 : ℝ, (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (-2 : ℝ) * z1 + (-3 : ℝ) * z2 ≤ (0 : ℝ) →
  (2 : ℝ) * z0 + (-1 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-2 : ℝ) * z0 + (4 : ℝ) * z1 ≤ (-1 : ℝ) →
  (0 : ℝ) ≤ (-5/29 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 h0 h1 h2 h3
  linear_combination (10/29 : ℝ) * h0 + (6/29 : ℝ) * h1 + (8/29 : ℝ) * h2 + (5/29 : ℝ) * h3

def claim25 : Prop :=
  (-5/29 : ℝ) < 0

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 : ℝ, (1/10 : ℝ) * z3 + (-1/5 : ℝ) * z4 + (-1/100 : ℝ) * z5 + (1/50 : ℝ) * z6 + (-1/25 : ℝ) * z7 + (-1/10 : ℝ) * z8 ≤ (0 : ℝ) →
  (-52/25 : ℝ) * z0 + (-223/25 : ℝ) * z1 + (-279/25 : ℝ) * z2 + (-1/10 : ℝ) * z3 + (1/5 : ℝ) * z4 + (1/100 : ℝ) * z5 + (-1/50 : ℝ) * z6 + (1/25 : ℝ) * z7 ≤ (-1/10 : ℝ) →
  (1 : ℝ) * z0 + (2 : ℝ) * z1 + (3 : ℝ) * z2 ≤ (0 : ℝ) →
  (-2 : ℝ) * z0 + (1 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (2 : ℝ) * z0 + (-4 : ℝ) * z1 ≤ (1 : ℝ) →
  (-1 : ℝ) * z8 ≤ (-1/5 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 h0 h1 h2 h3 h4
  linear_combination (10 : ℝ) * h0 + (10 : ℝ) * h1 + (204/5 : ℝ) * h2 + (54/5 : ℝ) * h3 + (4/5 : ℝ) * h4

def claim27 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 : ℝ, (-1 : ℝ) * z1 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (-2 : ℝ) * z1 + (-3 : ℝ) * z2 ≤ (0 : ℝ) →
  (2 : ℝ) * z0 + (-1 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-2 : ℝ) * z0 + (4 : ℝ) * z1 ≤ (-1 : ℝ) →
  (0 : ℝ) ≤ (-5/23 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 h0 h1 h2 h3
  linear_combination (10/23 : ℝ) * h0 + (2/23 : ℝ) * h1 + (6/23 : ℝ) * h2 + (5/23 : ℝ) * h3

def claim28 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 : ℝ, (-1 : ℝ) * z0 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (-2 : ℝ) * z1 + (-3 : ℝ) * z2 ≤ (0 : ℝ) →
  (2 : ℝ) * z0 + (-1 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-2 : ℝ) * z0 + (4 : ℝ) * z1 ≤ (-1 : ℝ) →
  (0 : ℝ) ≤ (-5/31 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 h0 h1 h2 h3
  linear_combination (10/31 : ℝ) * h0 + (4/31 : ℝ) * h1 + (12/31 : ℝ) * h2 + (5/31 : ℝ) * h3

def claim29 : Prop :=
  (-5/31 : ℝ) < 0

private theorem check29 : claim29 := by
  unfold claim29
  norm_num

def claim30 : Prop :=
  (-1 : ℝ) * (1/5 : ℝ) ≤ (0 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  (-1/50 : ℝ) * (1 : ℝ) + (-1/10 : ℝ) * (1/5 : ℝ) ≤ (0 : ℝ)

private theorem check31 : claim31 := by
  unfold claim31
  norm_num

def claim32 : Prop :=
  (1/50 : ℝ) * (1 : ℝ) + (-1/10 : ℝ) * (1/5 : ℝ) ≤ (0 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  norm_num

def claim33 : Prop :=
  (-1/10 : ℝ) * (1/5 : ℝ) ≤ (0 : ℝ)

private theorem check33 : claim33 := by
  unfold claim33
  norm_num

def claim34 : Prop :=
  (-1/5 : ℝ) * (1/5 : ℝ) ≤ (0 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  norm_num

def claim35 : Prop :=
  (-2/5 : ℝ) * (1/5 : ℝ) ≤ (0 : ℝ)

private theorem check35 : claim35 := by
  unfold claim35
  norm_num

def claim36 : Prop :=
  (1 : ℝ) * (-1/2 : ℝ) ≤ (0 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  norm_num

def claim37 : Prop :=
  (-1 : ℝ) * (1/2 : ℝ) ≤ (0 : ℝ)

private theorem check37 : claim37 := by
  unfold claim37
  norm_num

def claim38 : Prop :=
  (-52/25 : ℝ) * (-1/2 : ℝ) + (-223/25 : ℝ) * (-1/2 : ℝ) + (-279/25 : ℝ) * (1/2 : ℝ) + (-1/50 : ℝ) * (1 : ℝ) ≤ (-1/10 : ℝ)

private theorem check38 : claim38 := by
  unfold claim38
  norm_num

def claim39 : Prop :=
  (52/25 : ℝ) * (-1/2 : ℝ) + (223/25 : ℝ) * (-1/2 : ℝ) + (279/25 : ℝ) * (1/2 : ℝ) + (1/50 : ℝ) * (1 : ℝ) ≤ (1/10 : ℝ)

private theorem check39 : claim39 := by
  unfold claim39
  norm_num

def claim40 : Prop :=
  (-1 : ℝ) * (-1/2 : ℝ) + (-2 : ℝ) * (-1/2 : ℝ) + (-3 : ℝ) * (1/2 : ℝ) ≤ (0 : ℝ)

private theorem check40 : claim40 := by
  unfold claim40
  norm_num

def claim41 : Prop :=
  (1 : ℝ) * (-1/2 : ℝ) + (2 : ℝ) * (-1/2 : ℝ) + (3 : ℝ) * (1/2 : ℝ) ≤ (0 : ℝ)

private theorem check41 : claim41 := by
  unfold claim41
  norm_num

def claim42 : Prop :=
  (-2 : ℝ) * (-1/2 : ℝ) + (1 : ℝ) * (-1/2 : ℝ) + (-1 : ℝ) * (1/2 : ℝ) ≤ (0 : ℝ)

private theorem check42 : claim42 := by
  unfold claim42
  norm_num

def claim43 : Prop :=
  (2 : ℝ) * (-1/2 : ℝ) + (-1 : ℝ) * (-1/2 : ℝ) + (1 : ℝ) * (1/2 : ℝ) ≤ (0 : ℝ)

private theorem check43 : claim43 := by
  unfold claim43
  norm_num

def claim44 : Prop :=
  (-2 : ℝ) * (-1/2 : ℝ) + (4 : ℝ) * (-1/2 : ℝ) ≤ (-1 : ℝ)

private theorem check44 : claim44 := by
  unfold claim44
  norm_num

def claim45 : Prop :=
  (2 : ℝ) * (-1/2 : ℝ) + (-4 : ℝ) * (-1/2 : ℝ) ≤ (1 : ℝ)

private theorem check45 : claim45 := by
  unfold claim45
  norm_num

def claim46 : Prop :=
  (21/10 : ℝ) * (-1/2 : ℝ) + (-11/10 : ℝ) * (-1/2 : ℝ) + (6/5 : ℝ) * (1/2 : ℝ) ≤ (1/10 : ℝ)

private theorem check46 : claim46 := by
  unfold claim46
  norm_num

def claim47 : Prop :=
  (-21/10 : ℝ) * (-1/2 : ℝ) + (11/10 : ℝ) * (-1/2 : ℝ) + (-6/5 : ℝ) * (1/2 : ℝ) ≤ (-1/10 : ℝ)

private theorem check47 : claim47 := by
  unfold claim47
  norm_num

def claim48 : Prop :=
  (-14/5 : ℝ) * (-1/2 : ℝ) + (-6/5 : ℝ) * (-1/2 : ℝ) + (-18/5 : ℝ) * (1/2 : ℝ) ≤ (1/5 : ℝ)

private theorem check48 : claim48 := by
  unfold claim48
  norm_num

def claim49 : Prop :=
  (14/5 : ℝ) * (-1/2 : ℝ) + (6/5 : ℝ) * (-1/2 : ℝ) + (18/5 : ℝ) * (1/2 : ℝ) ≤ (-1/5 : ℝ)

private theorem check49 : claim49 := by
  unfold claim49
  norm_num

def claim50 : Prop :=
  (-1/5 : ℝ) * (-1/2 : ℝ) + (-24/5 : ℝ) * (-1/2 : ℝ) + (-27/5 : ℝ) * (1/2 : ℝ) ≤ (-1/5 : ℝ)

private theorem check50 : claim50 := by
  unfold claim50
  norm_num

def claim51 : Prop :=
  (1/5 : ℝ) * (-1/2 : ℝ) + (24/5 : ℝ) * (-1/2 : ℝ) + (27/5 : ℝ) * (1/2 : ℝ) ≤ (1/5 : ℝ)

private theorem check51 : claim51 := by
  unfold claim51
  norm_num

def claim52 : Prop :=
  (-27/5 : ℝ) * (-1/2 : ℝ) + (-23/5 : ℝ) * (-1/2 : ℝ) + (-54/5 : ℝ) * (1/2 : ℝ) ≤ (-2/5 : ℝ)

private theorem check52 : claim52 := by
  unfold claim52
  norm_num

def claim53 : Prop :=
  (27/5 : ℝ) * (-1/2 : ℝ) + (23/5 : ℝ) * (-1/2 : ℝ) + (54/5 : ℝ) * (1/2 : ℝ) ≤ (2/5 : ℝ)

private theorem check53 : claim53 := by
  unfold claim53
  norm_num

def claim54 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ, (1 : ℝ) * z5 ≤ (0 : ℝ) →
  (-1 : ℝ) * z6 + (-1 : ℝ) * z11 ≤ (0 : ℝ) →
  (-1 : ℝ) * z9 + (-1/5 : ℝ) * z11 ≤ (0 : ℝ) →
  (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (2 : ℝ) * z0 + (-1 : ℝ) * z1 + (1 : ℝ) * z2 + (-1 : ℝ) * z5 ≤ (0 : ℝ) →
  (-2 : ℝ) * z0 + (4 : ℝ) * z1 + (1 : ℝ) * z6 ≤ (-1 : ℝ) →
  (-1/5 : ℝ) * z0 + (-24/5 : ℝ) * z1 + (-27/5 : ℝ) * z2 + (1 : ℝ) * z9 ≤ (-1/5 : ℝ) →
  (-1 : ℝ) * z11 ≤ (-1 : ℝ)

private theorem check54 : claim54 := by
  unfold claim54
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 h0 h1 h2 h3 h4 h5 h6
  linear_combination (52/55 : ℝ) * h0 + (49/55 : ℝ) * h1 + (6/11 : ℝ) * h2 + (2 : ℝ) * h3 + (52/55 : ℝ) * h4 + (49/55 : ℝ) * h5 + (6/11 : ℝ) * h6

def claim55 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ, (-1 : ℝ) * z3 + (-1/10 : ℝ) * z11 ≤ (0 : ℝ) →
  (1 : ℝ) * z4 ≤ (0 : ℝ) →
  (-1 : ℝ) * z5 ≤ (0 : ℝ) →
  (-1 : ℝ) * z7 + (-1/10 : ℝ) * z11 ≤ (0 : ℝ) →
  (-52/25 : ℝ) * z0 + (-223/25 : ℝ) * z1 + (-279/25 : ℝ) * z2 + (1 : ℝ) * z3 ≤ (-1/10 : ℝ) →
  (1 : ℝ) * z0 + (2 : ℝ) * z1 + (3 : ℝ) * z2 + (-1 : ℝ) * z4 ≤ (0 : ℝ) →
  (-2 : ℝ) * z0 + (1 : ℝ) * z1 + (-1 : ℝ) * z2 + (1 : ℝ) * z5 ≤ (0 : ℝ) →
  (21/10 : ℝ) * z0 + (-11/10 : ℝ) * z1 + (6/5 : ℝ) * z2 + (1 : ℝ) * z7 ≤ (1/10 : ℝ) →
  (-1 : ℝ) * z11 ≤ (-1/9 : ℝ)

private theorem check55 : claim55 := by
  unfold claim55
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 h0 h1 h2 h3 h4 h5 h6 h7
  linear_combination (50/9 : ℝ) * h0 + (200/9 : ℝ) * h1 + (10 : ℝ) * h2 + (40/9 : ℝ) * h3 + (50/9 : ℝ) * h4 + (200/9 : ℝ) * h5 + (10 : ℝ) * h6 + (40/9 : ℝ) * h7

def claim56 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ, (-1 : ℝ) * z3 + (-1/10 : ℝ) * z11 ≤ (0 : ℝ) →
  (-1 : ℝ) * z6 + (-1 : ℝ) * z11 ≤ (0 : ℝ) →
  (1 : ℝ) * z8 + (-1/5 : ℝ) * z11 ≤ (0 : ℝ) →
  (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-52/25 : ℝ) * z0 + (-223/25 : ℝ) * z1 + (-279/25 : ℝ) * z2 + (1 : ℝ) * z3 ≤ (-1/10 : ℝ) →
  (-2 : ℝ) * z0 + (4 : ℝ) * z1 + (1 : ℝ) * z6 ≤ (-1 : ℝ) →
  (14/5 : ℝ) * z0 + (6/5 : ℝ) * z1 + (18/5 : ℝ) * z2 + (-1 : ℝ) * z8 ≤ (-1/5 : ℝ) →
  (-1 : ℝ) * z11 ≤ (-1 : ℝ)

private theorem check56 : claim56 := by
  unfold claim56
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 h0 h1 h2 h3 h4 h5 h6
  linear_combination (850/1817 : ℝ) * h0 + (1405/1817 : ℝ) * h1 + (1635/1817 : ℝ) * h2 + (3600/1817 : ℝ) * h3 + (850/1817 : ℝ) * h4 + (1405/1817 : ℝ) * h5 + (1635/1817 : ℝ) * h6

def claim57 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ, (1 : ℝ) * z5 ≤ (0 : ℝ) →
  (-1 : ℝ) * z6 + (-1 : ℝ) * z11 ≤ (0 : ℝ) →
  (-1 : ℝ) * z9 + (-1/5 : ℝ) * z11 ≤ (0 : ℝ) →
  (-1 : ℝ) * z1 ≤ (0 : ℝ) →
  (2 : ℝ) * z0 + (-1 : ℝ) * z1 + (1 : ℝ) * z2 + (-1 : ℝ) * z5 ≤ (0 : ℝ) →
  (-2 : ℝ) * z0 + (4 : ℝ) * z1 + (1 : ℝ) * z6 ≤ (-1 : ℝ) →
  (-1/5 : ℝ) * z0 + (-24/5 : ℝ) * z1 + (-27/5 : ℝ) * z2 + (1 : ℝ) * z9 ≤ (-1/5 : ℝ) →
  (-1 : ℝ) * z11 ≤ (-1 : ℝ)

private theorem check57 : claim57 := by
  unfold claim57
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 h0 h1 h2 h3 h4 h5 h6
  linear_combination (54/55 : ℝ) * h0 + (53/55 : ℝ) * h1 + (2/11 : ℝ) * h2 + (2 : ℝ) * h3 + (54/55 : ℝ) * h4 + (53/55 : ℝ) * h5 + (2/11 : ℝ) * h6

def claim58 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ, (1 : ℝ) * z5 ≤ (0 : ℝ) →
  (-1 : ℝ) * z6 + (-1 : ℝ) * z11 ≤ (0 : ℝ) →
  (-1 : ℝ) * z9 + (-1/5 : ℝ) * z11 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 ≤ (0 : ℝ) →
  (2 : ℝ) * z0 + (-1 : ℝ) * z1 + (1 : ℝ) * z2 + (-1 : ℝ) * z5 ≤ (0 : ℝ) →
  (-2 : ℝ) * z0 + (4 : ℝ) * z1 + (1 : ℝ) * z6 ≤ (-1 : ℝ) →
  (-1/5 : ℝ) * z0 + (-24/5 : ℝ) * z1 + (-27/5 : ℝ) * z2 + (1 : ℝ) * z9 ≤ (-1/5 : ℝ) →
  (-1 : ℝ) * z11 ≤ (-1 : ℝ)

private theorem check58 : claim58 := by
  unfold claim58
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 h0 h1 h2 h3 h4 h5 h6
  linear_combination (108/55 : ℝ) * h0 + (51/55 : ℝ) * h1 + (4/11 : ℝ) * h2 + (2 : ℝ) * h3 + (108/55 : ℝ) * h4 + (51/55 : ℝ) * h5 + (4/11 : ℝ) * h6

def claim59 : Prop :=
  (-1 : ℝ) * (1/9 : ℝ) ≤ (0 : ℝ)

private theorem check59 : claim59 := by
  unfold claim59
  norm_num

def claim60 : Prop :=
  (1 : ℝ) * (-1/90 : ℝ) + (-1/10 : ℝ) * (1/9 : ℝ) ≤ (0 : ℝ)

private theorem check60 : claim60 := by
  unfold claim60
  norm_num

def claim61 : Prop :=
  (-1 : ℝ) * (-1/90 : ℝ) + (-1/10 : ℝ) * (1/9 : ℝ) ≤ (0 : ℝ)

private theorem check61 : claim61 := by
  unfold claim61
  norm_num

def claim62 : Prop :=
  (0 : ℝ) ≤ (0 : ℝ)

private theorem check62 : claim62 := by
  unfold claim62
  norm_num

def claim63 : Prop :=
  (1 : ℝ) * (1/9 : ℝ) + (-1 : ℝ) * (1/9 : ℝ) ≤ (0 : ℝ)

private theorem check63 : claim63 := by
  unfold claim63
  norm_num

def claim64 : Prop :=
  (-1 : ℝ) * (1/9 : ℝ) + (-1 : ℝ) * (1/9 : ℝ) ≤ (0 : ℝ)

private theorem check64 : claim64 := by
  unfold claim64
  norm_num

def claim65 : Prop :=
  (1 : ℝ) * (-1/45 : ℝ) + (-1/5 : ℝ) * (1/9 : ℝ) ≤ (0 : ℝ)

private theorem check65 : claim65 := by
  unfold claim65
  norm_num

def claim66 : Prop :=
  (-1 : ℝ) * (-1/45 : ℝ) + (-1/5 : ℝ) * (1/9 : ℝ) ≤ (0 : ℝ)

private theorem check66 : claim66 := by
  unfold claim66
  norm_num

def claim67 : Prop :=
  (1 : ℝ) * (1/45 : ℝ) + (-1/5 : ℝ) * (1/9 : ℝ) ≤ (0 : ℝ)

private theorem check67 : claim67 := by
  unfold claim67
  norm_num

def claim68 : Prop :=
  (-1 : ℝ) * (1/45 : ℝ) + (-1/5 : ℝ) * (1/9 : ℝ) ≤ (0 : ℝ)

private theorem check68 : claim68 := by
  unfold claim68
  norm_num

def claim69 : Prop :=
  (1 : ℝ) * (2/45 : ℝ) + (-2/5 : ℝ) * (1/9 : ℝ) ≤ (0 : ℝ)

private theorem check69 : claim69 := by
  unfold claim69
  norm_num

def claim70 : Prop :=
  (-1 : ℝ) * (2/45 : ℝ) + (-2/5 : ℝ) * (1/9 : ℝ) ≤ (0 : ℝ)

private theorem check70 : claim70 := by
  unfold claim70
  norm_num

def claim71 : Prop :=
  (1 : ℝ) * (-5/9 : ℝ) ≤ (0 : ℝ)

private theorem check71 : claim71 := by
  unfold claim71
  norm_num

def claim72 : Prop :=
  (-1 : ℝ) * (5/9 : ℝ) ≤ (0 : ℝ)

private theorem check72 : claim72 := by
  unfold claim72
  norm_num

def claim73 : Prop :=
  (-52/25 : ℝ) * (-5/9 : ℝ) + (-223/25 : ℝ) * (-5/9 : ℝ) + (-279/25 : ℝ) * (5/9 : ℝ) + (1 : ℝ) * (-1/90 : ℝ) ≤ (-1/10 : ℝ)

private theorem check73 : claim73 := by
  unfold claim73
  norm_num

def claim74 : Prop :=
  (52/25 : ℝ) * (-5/9 : ℝ) + (223/25 : ℝ) * (-5/9 : ℝ) + (279/25 : ℝ) * (5/9 : ℝ) + (-1 : ℝ) * (-1/90 : ℝ) ≤ (1/10 : ℝ)

private theorem check74 : claim74 := by
  unfold claim74
  norm_num

def claim75 : Prop :=
  (-1 : ℝ) * (-5/9 : ℝ) + (-2 : ℝ) * (-5/9 : ℝ) + (-3 : ℝ) * (5/9 : ℝ) ≤ (0 : ℝ)

private theorem check75 : claim75 := by
  unfold claim75
  norm_num

def claim76 : Prop :=
  (1 : ℝ) * (-5/9 : ℝ) + (2 : ℝ) * (-5/9 : ℝ) + (3 : ℝ) * (5/9 : ℝ) ≤ (0 : ℝ)

private theorem check76 : claim76 := by
  unfold claim76
  norm_num

def claim77 : Prop :=
  (-2 : ℝ) * (-5/9 : ℝ) + (1 : ℝ) * (-5/9 : ℝ) + (-1 : ℝ) * (5/9 : ℝ) ≤ (0 : ℝ)

private theorem check77 : claim77 := by
  unfold claim77
  norm_num

def claim78 : Prop :=
  (2 : ℝ) * (-5/9 : ℝ) + (-1 : ℝ) * (-5/9 : ℝ) + (1 : ℝ) * (5/9 : ℝ) ≤ (0 : ℝ)

private theorem check78 : claim78 := by
  unfold claim78
  norm_num

def claim79 : Prop :=
  (-2 : ℝ) * (-5/9 : ℝ) + (4 : ℝ) * (-5/9 : ℝ) + (1 : ℝ) * (1/9 : ℝ) ≤ (-1 : ℝ)

private theorem check79 : claim79 := by
  unfold claim79
  norm_num

def claim80 : Prop :=
  (2 : ℝ) * (-5/9 : ℝ) + (-4 : ℝ) * (-5/9 : ℝ) + (-1 : ℝ) * (1/9 : ℝ) ≤ (1 : ℝ)

private theorem check80 : claim80 := by
  unfold claim80
  norm_num

def claim81 : Prop :=
  (21/10 : ℝ) * (-5/9 : ℝ) + (-11/10 : ℝ) * (-5/9 : ℝ) + (6/5 : ℝ) * (5/9 : ℝ) + (1 : ℝ) * (-1/90 : ℝ) ≤ (1/10 : ℝ)

private theorem check81 : claim81 := by
  unfold claim81
  norm_num

def claim82 : Prop :=
  (-21/10 : ℝ) * (-5/9 : ℝ) + (11/10 : ℝ) * (-5/9 : ℝ) + (-6/5 : ℝ) * (5/9 : ℝ) + (-1 : ℝ) * (-1/90 : ℝ) ≤ (-1/10 : ℝ)

private theorem check82 : claim82 := by
  unfold claim82
  norm_num

def claim83 : Prop :=
  (-14/5 : ℝ) * (-5/9 : ℝ) + (-6/5 : ℝ) * (-5/9 : ℝ) + (-18/5 : ℝ) * (5/9 : ℝ) + (1 : ℝ) * (-1/45 : ℝ) ≤ (1/5 : ℝ)

private theorem check83 : claim83 := by
  unfold claim83
  norm_num

def claim84 : Prop :=
  (14/5 : ℝ) * (-5/9 : ℝ) + (6/5 : ℝ) * (-5/9 : ℝ) + (18/5 : ℝ) * (5/9 : ℝ) + (-1 : ℝ) * (-1/45 : ℝ) ≤ (-1/5 : ℝ)

private theorem check84 : claim84 := by
  unfold claim84
  norm_num

def claim85 : Prop :=
  (-1/5 : ℝ) * (-5/9 : ℝ) + (-24/5 : ℝ) * (-5/9 : ℝ) + (-27/5 : ℝ) * (5/9 : ℝ) + (1 : ℝ) * (1/45 : ℝ) ≤ (-1/5 : ℝ)

private theorem check85 : claim85 := by
  unfold claim85
  norm_num

def claim86 : Prop :=
  (1/5 : ℝ) * (-5/9 : ℝ) + (24/5 : ℝ) * (-5/9 : ℝ) + (27/5 : ℝ) * (5/9 : ℝ) + (-1 : ℝ) * (1/45 : ℝ) ≤ (1/5 : ℝ)

private theorem check86 : claim86 := by
  unfold claim86
  norm_num

def claim87 : Prop :=
  (-27/5 : ℝ) * (-5/9 : ℝ) + (-23/5 : ℝ) * (-5/9 : ℝ) + (-54/5 : ℝ) * (5/9 : ℝ) + (1 : ℝ) * (2/45 : ℝ) ≤ (-2/5 : ℝ)

private theorem check87 : claim87 := by
  unfold claim87
  norm_num

def claim88 : Prop :=
  (27/5 : ℝ) * (-5/9 : ℝ) + (23/5 : ℝ) * (-5/9 : ℝ) + (54/5 : ℝ) * (5/9 : ℝ) + (-1 : ℝ) * (2/45 : ℝ) ≤ (2/5 : ℝ)

private theorem check88 : claim88 := by
  unfold claim88
  norm_num

def claim89 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (0 : ℝ) ≤ (-1/50 : ℝ) →
  (0 : ℝ) ≤ (-1/50 : ℝ)

private theorem check89 : claim89 := by
  unfold claim89
  intro z0 z1 z2 z3 h0
  linear_combination (1 : ℝ) * h0

def claim90 : Prop :=
  (-1/50 : ℝ) < 0

private theorem check90 : claim90 := by
  unfold claim90
  norm_num

def claim91 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (2/5 : ℝ) * z0 + (-1/50 : ℝ) * z1 + (-1/25 : ℝ) * z2 + (2/25 : ℝ) * z3 ≤ (0 : ℝ) →
  (-2/5 : ℝ) * z0 + (1/50 : ℝ) * z1 + (1/25 : ℝ) * z2 + (-2/25 : ℝ) * z3 ≤ (-1/25 : ℝ) →
  (0 : ℝ) ≤ (-1/50 : ℝ)

private theorem check91 : claim91 := by
  unfold claim91
  intro z0 z1 z2 z3 h0 h1
  linear_combination (1/2 : ℝ) * h0 + (1/2 : ℝ) * h1

def claim92 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-2/5 : ℝ) * z0 + (-4/25 : ℝ) * z3 ≤ (0 : ℝ) →
  (2/5 : ℝ) * z0 + (4/25 : ℝ) * z3 ≤ (-1/25 : ℝ) →
  (0 : ℝ) ≤ (-1/50 : ℝ)

private theorem check92 : claim92 := by
  unfold claim92
  intro z0 z1 z2 z3 h0 h1
  linear_combination (1/2 : ℝ) * h0 + (1/2 : ℝ) * h1

def claim93 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (2/5 : ℝ) * z0 + (-1/50 : ℝ) * z1 + (-1/25 : ℝ) * z2 + (2/25 : ℝ) * z3 ≤ (0 : ℝ) →
  (-2/5 : ℝ) * z0 + (1/50 : ℝ) * z1 + (1/25 : ℝ) * z2 + (-2/25 : ℝ) * z3 ≤ (-2/25 : ℝ) →
  (0 : ℝ) ≤ (-1/25 : ℝ)

private theorem check93 : claim93 := by
  unfold claim93
  intro z0 z1 z2 z3 h0 h1
  linear_combination (1/2 : ℝ) * h0 + (1/2 : ℝ) * h1

def claim94 : Prop :=
  (-1/25 : ℝ) < 0

private theorem check94 : claim94 := by
  unfold claim94
  norm_num

def claim95 : Prop :=
  (-1/5 : ℝ) * (2 : ℝ) ≤ (0 : ℝ)

private theorem check95 : claim95 := by
  unfold claim95
  norm_num

def claim96 : Prop :=
  (-1/25 : ℝ) * (2 : ℝ) ≤ (0 : ℝ)

private theorem check96 : claim96 := by
  unfold claim96
  norm_num

def claim97 : Prop :=
  (-1/50 : ℝ) * (2 : ℝ) ≤ (0 : ℝ)

private theorem check97 : claim97 := by
  unfold claim97
  norm_num

def claim98 : Prop :=
  (-2/25 : ℝ) * (2 : ℝ) ≤ (0 : ℝ)

private theorem check98 : claim98 := by
  unfold claim98
  norm_num

def claim99 : Prop :=
  (-1/2 : ℝ) * (2 : ℝ) ≤ (0 : ℝ)

private theorem check99 : claim99 := by
  unfold claim99
  norm_num

def claim100 : Prop :=
  (-1 : ℝ) * (2 : ℝ) ≤ (0 : ℝ)

private theorem check100 : claim100 := by
  unfold claim100
  norm_num

def claim101 : Prop :=
  (-1/2 : ℝ) * (2 : ℝ) ≤ (-1 : ℝ)

private theorem check101 : claim101 := by
  unfold claim101
  norm_num

def claim102 : Prop :=
  (1/2 : ℝ) * (2 : ℝ) ≤ (1 : ℝ)

private theorem check102 : claim102 := by
  unfold claim102
  norm_num

def claim103 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, (-1/2 : ℝ) * z4 ≤ (-1 : ℝ) →
  (-29/8 : ℝ) * z4 ≤ (-29/4 : ℝ)

private theorem check103 : claim103 := by
  unfold claim103
  intro z0 z1 z2 z3 z4 h0
  linear_combination (29/4 : ℝ) * h0

def claim104 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, (1/2 : ℝ) * z4 ≤ (1 : ℝ) →
  (29/8 : ℝ) * z4 ≤ (29/4 : ℝ)

private theorem check104 : claim104 := by
  unfold claim104
  intro z0 z1 z2 z3 z4 h0
  linear_combination (29/4 : ℝ) * h0

def claim105 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-2/5 : ℝ) * z0 + (-4/25 : ℝ) * z3 ≤ (0 : ℝ) →
  (2/5 : ℝ) * z0 + (4/25 : ℝ) * z3 ≤ (-2/25 : ℝ) →
  (0 : ℝ) ≤ (-1/25 : ℝ)

private theorem check105 : claim105 := by
  unfold claim105
  intro z0 z1 z2 z3 h0 h1
  linear_combination (1/2 : ℝ) * h0 + (1/2 : ℝ) * h1

theorem constraints : ((((((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ ((claim9 ∧ claim10) ∧ (claim11 ∧ claim12)))) ∧ (((claim13 ∧ (claim14 ∧ claim15)) ∧ (claim16 ∧ (claim17 ∧ claim18))) ∧ ((claim19 ∧ (claim20 ∧ claim21)) ∧ ((claim22 ∧ claim23) ∧ (claim24 ∧ claim25))))) ∧ ((((claim26 ∧ (claim27 ∧ claim28)) ∧ (claim29 ∧ (claim30 ∧ claim31))) ∧ ((claim32 ∧ (claim33 ∧ claim34)) ∧ ((claim35 ∧ claim36) ∧ (claim37 ∧ claim38)))) ∧ (((claim39 ∧ (claim40 ∧ claim41)) ∧ ((claim42 ∧ claim43) ∧ (claim44 ∧ claim45))) ∧ ((claim46 ∧ (claim47 ∧ claim48)) ∧ ((claim49 ∧ claim50) ∧ (claim51 ∧ claim52)))))) ∧ (((((claim53 ∧ (claim54 ∧ claim55)) ∧ (claim56 ∧ (claim57 ∧ claim58))) ∧ ((claim59 ∧ (claim60 ∧ claim61)) ∧ ((claim62 ∧ claim63) ∧ (claim64 ∧ claim65)))) ∧ (((claim66 ∧ (claim67 ∧ claim68)) ∧ (claim69 ∧ (claim70 ∧ claim71))) ∧ ((claim72 ∧ (claim73 ∧ claim74)) ∧ ((claim75 ∧ claim76) ∧ (claim77 ∧ claim78))))) ∧ ((((claim79 ∧ (claim80 ∧ claim81)) ∧ (claim82 ∧ (claim83 ∧ claim84))) ∧ ((claim85 ∧ (claim86 ∧ claim87)) ∧ ((claim88 ∧ claim89) ∧ (claim90 ∧ claim91)))) ∧ (((claim92 ∧ (claim93 ∧ claim94)) ∧ ((claim95 ∧ claim96) ∧ (claim97 ∧ claim98))) ∧ ((claim99 ∧ (claim100 ∧ claim101)) ∧ ((claim102 ∧ claim103) ∧ (claim104 ∧ claim105))))))) :=
  ⟨⟨⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨⟨check9, check10⟩, ⟨check11, check12⟩⟩⟩⟩, ⟨⟨⟨check13, ⟨check14, check15⟩⟩, ⟨check16, ⟨check17, check18⟩⟩⟩, ⟨⟨check19, ⟨check20, check21⟩⟩, ⟨⟨check22, check23⟩, ⟨check24, check25⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check26, ⟨check27, check28⟩⟩, ⟨check29, ⟨check30, check31⟩⟩⟩, ⟨⟨check32, ⟨check33, check34⟩⟩, ⟨⟨check35, check36⟩, ⟨check37, check38⟩⟩⟩⟩, ⟨⟨⟨check39, ⟨check40, check41⟩⟩, ⟨⟨check42, check43⟩, ⟨check44, check45⟩⟩⟩, ⟨⟨check46, ⟨check47, check48⟩⟩, ⟨⟨check49, check50⟩, ⟨check51, check52⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check53, ⟨check54, check55⟩⟩, ⟨check56, ⟨check57, check58⟩⟩⟩, ⟨⟨check59, ⟨check60, check61⟩⟩, ⟨⟨check62, check63⟩, ⟨check64, check65⟩⟩⟩⟩, ⟨⟨⟨check66, ⟨check67, check68⟩⟩, ⟨check69, ⟨check70, check71⟩⟩⟩, ⟨⟨check72, ⟨check73, check74⟩⟩, ⟨⟨check75, check76⟩, ⟨check77, check78⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check79, ⟨check80, check81⟩⟩, ⟨check82, ⟨check83, check84⟩⟩⟩, ⟨⟨check85, ⟨check86, check87⟩⟩, ⟨⟨check88, check89⟩, ⟨check90, check91⟩⟩⟩⟩, ⟨⟨⟨check92, ⟨check93, check94⟩⟩, ⟨⟨check95, check96⟩, ⟨check97, check98⟩⟩⟩, ⟨⟨check99, ⟨check100, check101⟩⟩, ⟨⟨check102, check103⟩, ⟨check104, check105⟩⟩⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Revise.parallel
#print axioms Revise.cycle
#print axioms Revise.invisible
#print axioms Revise.tight
#print axioms Revise.coupling
#print axioms Revise.charged_energy
