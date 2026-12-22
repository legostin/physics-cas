-- Compiled observation bounds, witnesses, first-step conflicts and action products.
-- Assembly, search, forecast intervals and principal-minor expansion are external.
import PhysicsCAS.Waves

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1/64 : ℝ) * z0 ≤ (46891/96000000 : ℝ) →
  (-1 : ℝ) * z0 ≤ (46891/1500000 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 z3 z4 z5 h0
  linear_combination (64 : ℝ) * h0

def claim1 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1/64 : ℝ) * z0 ≤ (-234359/480000000 : ℝ) →
  (1 : ℝ) * z0 ≤ (-234359/7500000 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 z2 z3 z4 z5 h0
  linear_combination (64 : ℝ) * h0

def claim2 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1/64 : ℝ) * z1 ≤ (-156247/20000000 : ℝ) →
  (-1 : ℝ) * z1 ≤ (-156247/312500 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 z1 z2 z3 z4 z5 h0
  linear_combination (64 : ℝ) * h0

def claim3 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1/64 : ℝ) * z1 ≤ (156251/20000000 : ℝ) →
  (1 : ℝ) * z1 ≤ (156251/312500 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro z0 z1 z2 z3 z4 z5 h0
  linear_combination (64 : ℝ) * h0

def claim4 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1/64 : ℝ) * z0 + (-1/64 : ℝ) * z2 + (-1/64 : ℝ) * z4 ≤ (-1578109/96000000 : ℝ) →
  (1/64 : ℝ) * z0 + (1/16 : ℝ) * z2 + (1/4 : ℝ) * z4 ≤ (39765641/480000000 : ℝ) →
  (1/64 : ℝ) * z0 ≤ (-234359/480000000 : ℝ) →
  (-1 : ℝ) * z2 ≤ (-234371/234375 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (256/3 : ℝ) * h0 + (16/3 : ℝ) * h1 + (80 : ℝ) * h2

def claim5 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1/64 : ℝ) * z0 + (1/64 : ℝ) * z2 + (1/64 : ℝ) * z4 ≤ (7890641/480000000 : ℝ) →
  (-1/64 : ℝ) * z0 + (-1/16 : ℝ) * z2 + (-1/4 : ℝ) * z4 ≤ (-7953109/96000000 : ℝ) →
  (-1/64 : ℝ) * z0 ≤ (46891/96000000 : ℝ) →
  (1 : ℝ) * z2 ≤ (234379/234375 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (256/3 : ℝ) * h0 + (16/3 : ℝ) * h1 + (80 : ℝ) * h2

def claim6 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1/64 : ℝ) * z1 + (-1/64 : ℝ) * z3 + (-1/64 : ℝ) * z5 ≤ (-156247/20000000 : ℝ) →
  (1/64 : ℝ) * z1 + (1/16 : ℝ) * z3 + (1/4 : ℝ) * z5 ≤ (156251/20000000 : ℝ) →
  (1/64 : ℝ) * z1 ≤ (156251/20000000 : ℝ) →
  (-1 : ℝ) * z3 ≤ (4/234375 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (256/3 : ℝ) * h0 + (16/3 : ℝ) * h1 + (80 : ℝ) * h2

def claim7 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1/64 : ℝ) * z1 + (1/64 : ℝ) * z3 + (1/64 : ℝ) * z5 ≤ (156251/20000000 : ℝ) →
  (-1/64 : ℝ) * z1 + (-1/16 : ℝ) * z3 + (-1/4 : ℝ) * z5 ≤ (-156247/20000000 : ℝ) →
  (-1/64 : ℝ) * z1 ≤ (-156247/20000000 : ℝ) →
  (1 : ℝ) * z3 ≤ (4/234375 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (256/3 : ℝ) * h0 + (16/3 : ℝ) * h1 + (80 : ℝ) * h2

def claim8 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1/64 : ℝ) * z0 + (1/64 : ℝ) * z2 + (1/64 : ℝ) * z4 ≤ (7890641/480000000 : ℝ) →
  (-1/64 : ℝ) * z0 + (-1/16 : ℝ) * z2 + (-1/4 : ℝ) * z4 ≤ (-7953109/96000000 : ℝ) →
  (-1/64 : ℝ) * z0 ≤ (46891/96000000 : ℝ) →
  (-1 : ℝ) * z4 ≤ (-78121/937500 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (64/3 : ℝ) * h0 + (16/3 : ℝ) * h1 + (16 : ℝ) * h2

def claim9 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1/64 : ℝ) * z0 + (-1/64 : ℝ) * z2 + (-1/64 : ℝ) * z4 ≤ (-1578109/96000000 : ℝ) →
  (1/64 : ℝ) * z0 + (1/16 : ℝ) * z2 + (1/4 : ℝ) * z4 ≤ (39765641/480000000 : ℝ) →
  (1/64 : ℝ) * z0 ≤ (-234359/480000000 : ℝ) →
  (1 : ℝ) * z4 ≤ (26043/312500 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (64/3 : ℝ) * h0 + (16/3 : ℝ) * h1 + (16 : ℝ) * h2

def claim10 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1/64 : ℝ) * z1 + (1/64 : ℝ) * z3 + (1/64 : ℝ) * z5 ≤ (156251/20000000 : ℝ) →
  (-1/64 : ℝ) * z1 + (-1/16 : ℝ) * z3 + (-1/4 : ℝ) * z5 ≤ (-156247/20000000 : ℝ) →
  (-1/64 : ℝ) * z1 ≤ (-156247/20000000 : ℝ) →
  (-1 : ℝ) * z5 ≤ (1/234375 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (64/3 : ℝ) * h0 + (16/3 : ℝ) * h1 + (16 : ℝ) * h2

def claim11 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1/64 : ℝ) * z1 + (-1/64 : ℝ) * z3 + (-1/64 : ℝ) * z5 ≤ (-156247/20000000 : ℝ) →
  (1/64 : ℝ) * z1 + (1/16 : ℝ) * z3 + (1/4 : ℝ) * z5 ≤ (156251/20000000 : ℝ) →
  (1/64 : ℝ) * z1 ≤ (156251/20000000 : ℝ) →
  (1 : ℝ) * z5 ≤ (1/234375 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (64/3 : ℝ) * h0 + (16/3 : ℝ) * h1 + (16 : ℝ) * h2

def claim12 : Prop :=
  |(1/64 : ℝ) * (-1/32 : ℝ) + (1/64 : ℝ) * (1 : ℝ) + (1/64 : ℝ) * (1/12 : ℝ) - (7890593/480000000 : ℝ)| ≤ (1/10000000 : ℝ) ∧
  |(1/64 : ℝ) * (1/2 : ℝ) + (1/64 : ℝ) * (0 : ℝ) + (1/64 : ℝ) * (0 : ℝ) - (156249/20000000 : ℝ)| ≤ (1/10000000 : ℝ) ∧
  |(1/64 : ℝ) * (-1/32 : ℝ) + (1/16 : ℝ) * (1 : ℝ) + (1/4 : ℝ) * (1/12 : ℝ) - (39765593/480000000 : ℝ)| ≤ (1/10000000 : ℝ) ∧
  |(1/64 : ℝ) * (1/2 : ℝ) + (1/16 : ℝ) * (0 : ℝ) + (1/4 : ℝ) * (0 : ℝ) - (156249/20000000 : ℝ)| ≤ (1/10000000 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num [abs_le]

def claim13 : Prop :=
  |(1/64 : ℝ) * (-1/32 : ℝ) - (-234407/480000000 : ℝ)| ≤ (1/10000000 : ℝ) ∧
  |(1/64 : ℝ) * (1/2 : ℝ) - (156249/20000000 : ℝ)| ≤ (1/10000000 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num [abs_le]

def claim14 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1/64 : ℝ) * z0 ≤ (234631/3840000000 : ℝ) →
  (-1 : ℝ) * z0 ≤ (234631/60000000 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  intro z0 z1 z2 z3 z4 z5 h0
  linear_combination (64 : ℝ) * h0

def claim15 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1/64 : ℝ) * z0 ≤ (-233863/3840000000 : ℝ) →
  (1 : ℝ) * z0 ≤ (-233863/60000000 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  intro z0 z1 z2 z3 z4 z5 h0
  linear_combination (64 : ℝ) * h0

def claim16 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1/64 : ℝ) * z1 ≤ (-78121/80000000 : ℝ) →
  (-1 : ℝ) * z1 ≤ (-78121/1250000 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  intro z0 z1 z2 z3 z4 z5 h0
  linear_combination (64 : ℝ) * h0

def claim17 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1/64 : ℝ) * z1 ≤ (78137/80000000 : ℝ) →
  (1 : ℝ) * z1 ≤ (78137/1250000 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  intro z0 z1 z2 z3 z4 z5 h0
  linear_combination (64 : ℝ) * h0

def claim18 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1/64 : ℝ) * z0 + (-1/64 : ℝ) * z2 + (-1/64 : ℝ) * z4 ≤ (-2630123/1280000000 : ℝ) →
  (1/64 : ℝ) * z0 + (1/16 : ℝ) * z2 + (1/4 : ℝ) * z4 ≤ (13255379/1280000000 : ℝ) →
  (1/64 : ℝ) * z0 ≤ (-233863/3840000000 : ℝ) →
  (-1 : ℝ) * z2 ≤ (-234343/1875000 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (256/3 : ℝ) * h0 + (16/3 : ℝ) * h1 + (80 : ℝ) * h2

def claim19 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1/64 : ℝ) * z0 + (1/64 : ℝ) * z2 + (1/64 : ℝ) * z4 ≤ (2630379/1280000000 : ℝ) →
  (-1/64 : ℝ) * z0 + (-1/16 : ℝ) * z2 + (-1/4 : ℝ) * z4 ≤ (-13255123/1280000000 : ℝ) →
  (-1/64 : ℝ) * z0 ≤ (234631/3840000000 : ℝ) →
  (1 : ℝ) * z2 ≤ (234407/1875000 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (256/3 : ℝ) * h0 + (16/3 : ℝ) * h1 + (80 : ℝ) * h2

def claim20 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1/64 : ℝ) * z1 + (-1/64 : ℝ) * z3 + (-1/64 : ℝ) * z5 ≤ (-4296863/240000000 : ℝ) →
  (1/64 : ℝ) * z1 + (1/16 : ℝ) * z3 + (1/4 : ℝ) * z5 ≤ (20234411/240000000 : ℝ) →
  (1/64 : ℝ) * z1 ≤ (78137/80000000 : ℝ) →
  (-1 : ℝ) * z3 ≤ (-234371/234375 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (256/3 : ℝ) * h0 + (16/3 : ℝ) * h1 + (80 : ℝ) * h2

def claim21 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1/64 : ℝ) * z1 + (1/64 : ℝ) * z3 + (1/64 : ℝ) * z5 ≤ (4296911/240000000 : ℝ) →
  (-1/64 : ℝ) * z1 + (-1/16 : ℝ) * z3 + (-1/4 : ℝ) * z5 ≤ (-20234363/240000000 : ℝ) →
  (-1/64 : ℝ) * z1 ≤ (-78121/80000000 : ℝ) →
  (1 : ℝ) * z3 ≤ (234379/234375 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (256/3 : ℝ) * h0 + (16/3 : ℝ) * h1 + (80 : ℝ) * h2

def claim22 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1/64 : ℝ) * z0 + (1/64 : ℝ) * z2 + (1/64 : ℝ) * z4 ≤ (2630379/1280000000 : ℝ) →
  (-1/64 : ℝ) * z0 + (-1/16 : ℝ) * z2 + (-1/4 : ℝ) * z4 ≤ (-13255123/1280000000 : ℝ) →
  (-1/64 : ℝ) * z0 ≤ (234631/3840000000 : ℝ) →
  (-1 : ℝ) * z4 ≤ (-26031/2500000 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (64/3 : ℝ) * h0 + (16/3 : ℝ) * h1 + (16 : ℝ) * h2

def claim23 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1/64 : ℝ) * z0 + (-1/64 : ℝ) * z2 + (-1/64 : ℝ) * z4 ≤ (-2630123/1280000000 : ℝ) →
  (1/64 : ℝ) * z0 + (1/16 : ℝ) * z2 + (1/4 : ℝ) * z4 ≤ (13255379/1280000000 : ℝ) →
  (1/64 : ℝ) * z0 ≤ (-233863/3840000000 : ℝ) →
  (1 : ℝ) * z4 ≤ (78157/7500000 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (64/3 : ℝ) * h0 + (16/3 : ℝ) * h1 + (16 : ℝ) * h2

def claim24 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1/64 : ℝ) * z1 + (1/64 : ℝ) * z3 + (1/64 : ℝ) * z5 ≤ (4296911/240000000 : ℝ) →
  (-1/64 : ℝ) * z1 + (-1/16 : ℝ) * z3 + (-1/4 : ℝ) * z5 ≤ (-20234363/240000000 : ℝ) →
  (-1/64 : ℝ) * z1 ≤ (-78121/80000000 : ℝ) →
  (-1 : ℝ) * z5 ≤ (-78121/937500 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (64/3 : ℝ) * h0 + (16/3 : ℝ) * h1 + (16 : ℝ) * h2

def claim25 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1/64 : ℝ) * z1 + (-1/64 : ℝ) * z3 + (-1/64 : ℝ) * z5 ≤ (-4296863/240000000 : ℝ) →
  (1/64 : ℝ) * z1 + (1/16 : ℝ) * z3 + (1/4 : ℝ) * z5 ≤ (20234411/240000000 : ℝ) →
  (1/64 : ℝ) * z1 ≤ (78137/80000000 : ℝ) →
  (1 : ℝ) * z5 ≤ (26043/312500 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (64/3 : ℝ) * h0 + (16/3 : ℝ) * h1 + (16 : ℝ) * h2

def claim26 : Prop :=
  |(1/64 : ℝ) * (-1/256 : ℝ) + (1/64 : ℝ) * (1/8 : ℝ) + (1/64 : ℝ) * (1/96 : ℝ) - (2630251/1280000000 : ℝ)| ≤ (1/10000000 : ℝ) ∧
  |(1/64 : ℝ) * (1/16 : ℝ) + (1/64 : ℝ) * (1 : ℝ) + (1/64 : ℝ) * (1/12 : ℝ) - (4296887/240000000 : ℝ)| ≤ (1/10000000 : ℝ) ∧
  |(1/64 : ℝ) * (-1/256 : ℝ) + (1/16 : ℝ) * (1/8 : ℝ) + (1/4 : ℝ) * (1/96 : ℝ) - (13255251/1280000000 : ℝ)| ≤ (1/10000000 : ℝ) ∧
  |(1/64 : ℝ) * (1/16 : ℝ) + (1/16 : ℝ) * (1 : ℝ) + (1/4 : ℝ) * (1/12 : ℝ) - (20234387/240000000 : ℝ)| ≤ (1/10000000 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  norm_num [abs_le]

def claim27 : Prop :=
  |(1/64 : ℝ) * (-1/256 : ℝ) - (-234247/3840000000 : ℝ)| ≤ (1/10000000 : ℝ) ∧
  |(1/64 : ℝ) * (1/16 : ℝ) - (78129/80000000 : ℝ)| ≤ (1/10000000 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  norm_num [abs_le]

def claim28 : Prop :=
  ∀ q : ℝ, ((1/4 : ℝ) * q^2 + (3 : ℝ) * q^1 + (3/32 : ℝ) * q^0) * ((1/12 : ℝ) * q^2 + (1 : ℝ) * q^1 + (-1/32 : ℝ) * q^0) + ((-1 : ℝ) * q^0) * ((1/96 : ℝ) * q^2 + (1/8 : ℝ) * q^1 + (-1/256 : ℝ) * q^0) = ((1/48 : ℝ) * q^4 + (1/2 : ℝ) * q^3 + (287/96 : ℝ) * q^2 + (-1/8 : ℝ) * q^1 + (1/1024 : ℝ) * q^0)

private theorem check28 : claim28 := by
  unfold claim28
  intro q
  ring

def claim29 : Prop :=
  ∀ q : ℝ, ((1/4 : ℝ) * q^2 + (3 : ℝ) * q^1 + (3/32 : ℝ) * q^0) * ((1/2 : ℝ) * q^0) + ((-1 : ℝ) * q^0) * ((1/12 : ℝ) * q^2 + (1 : ℝ) * q^1 + (1/16 : ℝ) * q^0) = ((1/24 : ℝ) * q^2 + (1/2 : ℝ) * q^1 + (-1/64 : ℝ) * q^0)

private theorem check29 : claim29 := by
  unfold claim29
  intro q
  ring

def claim30 : Prop :=
  ∀ q : ℝ, 0 < q → 0 < ((1/4 : ℝ) * q^2 + (3 : ℝ) * q^1 + (3/32 : ℝ) * q^0)

private theorem check30 : claim30 := by
  unfold claim30
  intro q h
  positivity

def claim31 : Prop :=
  ∀ q : ℝ, ((-1 : ℝ) * q^0) * ((1/12 : ℝ) * q^2 + (1 : ℝ) * q^1 + (-1/32 : ℝ) * q^0) + ((12 : ℝ) * q^0) * ((1/96 : ℝ) * q^2 + (1/8 : ℝ) * q^1 + (-1/256 : ℝ) * q^0) = ((1/24 : ℝ) * q^2 + (1/2 : ℝ) * q^1 + (-1/64 : ℝ) * q^0)

private theorem check31 : claim31 := by
  unfold claim31
  intro q
  ring

def claim32 : Prop :=
  ∀ q : ℝ, ((-1 : ℝ) * q^0) * ((1/2 : ℝ) * q^0) + ((12 : ℝ) * q^0) * ((1/12 : ℝ) * q^2 + (1 : ℝ) * q^1 + (1/16 : ℝ) * q^0) = ((1 : ℝ) * q^2 + (12 : ℝ) * q^1 + (1/4 : ℝ) * q^0)

private theorem check32 : claim32 := by
  unfold claim32
  intro q
  ring

def claim33 : Prop :=
  ∀ q : ℝ, 0 < q → 0 < ((3 : ℝ) * q^2 + (36 : ℝ) * q^1 + (1/8 : ℝ) * q^0)

private theorem check33 : claim33 := by
  unfold claim33
  intro q h
  positivity

def claim34 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1/64 : ℝ) * z0 + (1/64 : ℝ) * z2 + (1/64 : ℝ) * z4 ≤ (7890641/480000000 : ℝ) →
  (-1/64 : ℝ) * z1 + (-1/64 : ℝ) * z3 + (-1/64 : ℝ) * z5 ≤ (-156247/20000000 : ℝ) →
  (-1/64 : ℝ) * z0 + (-1/16 : ℝ) * z2 + (-1/4 : ℝ) * z4 ≤ (-7953109/96000000 : ℝ) →
  (1/64 : ℝ) * z1 + (1/16 : ℝ) * z3 + (1/4 : ℝ) * z5 ≤ (156251/20000000 : ℝ) →
  (-1/64 : ℝ) * z0 ≤ (46891/96000000 : ℝ) →
  (1/64 : ℝ) * z1 ≤ (156251/20000000 : ℝ) →
  (1/64 : ℝ) * z0 + (-1/64 : ℝ) * z1 + (1/8 : ℝ) * z2 + (-1/8 : ℝ) * z3 + (1 : ℝ) * z4 + (-1 : ℝ) * z5 ≤ (66015641/480000000 : ℝ) →
  (0 : ℝ) ≤ (-3749729/60000000 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2 h3 h4 h5 h6
  linear_combination (32/3 : ℝ) * h0 + (32/3 : ℝ) * h1 + (14/3 : ℝ) * h2 + (14/3 : ℝ) * h3 + (7 : ℝ) * h4 + (7 : ℝ) * h5 + (1 : ℝ) * h6

def claim35 : Prop :=
  (-3749729/60000000 : ℝ) < 0

private theorem check35 : claim35 := by
  unfold claim35
  norm_num

def claim36 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1/64 : ℝ) * z0 + (-1/64 : ℝ) * z2 + (-1/64 : ℝ) * z4 ≤ (-2630123/1280000000 : ℝ) →
  (1/64 : ℝ) * z1 + (1/64 : ℝ) * z3 + (1/64 : ℝ) * z5 ≤ (4296911/240000000 : ℝ) →
  (1/64 : ℝ) * z0 + (1/16 : ℝ) * z2 + (1/4 : ℝ) * z4 ≤ (13255379/1280000000 : ℝ) →
  (-1/64 : ℝ) * z1 + (-1/16 : ℝ) * z3 + (-1/4 : ℝ) * z5 ≤ (-20234363/240000000 : ℝ) →
  (1/64 : ℝ) * z0 ≤ (-233863/3840000000 : ℝ) →
  (-1/64 : ℝ) * z1 ≤ (-78121/80000000 : ℝ) →
  (-1/64 : ℝ) * z0 + (1/64 : ℝ) * z1 + (-1/8 : ℝ) * z2 + (1/8 : ℝ) * z3 + (-1 : ℝ) * z4 + (1 : ℝ) * z5 ≤ (493984631/3840000000 : ℝ) →
  (0 : ℝ) ≤ (-3280979/60000000 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2 h3 h4 h5 h6
  linear_combination (32/3 : ℝ) * h0 + (32/3 : ℝ) * h1 + (14/3 : ℝ) * h2 + (14/3 : ℝ) * h3 + (7 : ℝ) * h4 + (7 : ℝ) * h5 + (1 : ℝ) * h6

def claim37 : Prop :=
  (-3280979/60000000 : ℝ) < 0

private theorem check37 : claim37 := by
  unfold claim37
  norm_num

theorem constraints : (((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ (claim7 ∧ claim8)))) ∧ (((claim9 ∧ claim10) ∧ (claim11 ∧ (claim12 ∧ claim13))) ∧ ((claim14 ∧ claim15) ∧ (claim16 ∧ (claim17 ∧ claim18))))) ∧ ((((claim19 ∧ claim20) ∧ (claim21 ∧ claim22)) ∧ ((claim23 ∧ claim24) ∧ (claim25 ∧ (claim26 ∧ claim27)))) ∧ (((claim28 ∧ claim29) ∧ (claim30 ∧ (claim31 ∧ claim32))) ∧ ((claim33 ∧ claim34) ∧ (claim35 ∧ (claim36 ∧ claim37)))))) :=
  ⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, ⟨check7, check8⟩⟩⟩⟩, ⟨⟨⟨check9, check10⟩, ⟨check11, ⟨check12, check13⟩⟩⟩, ⟨⟨check14, check15⟩, ⟨check16, ⟨check17, check18⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check19, check20⟩, ⟨check21, check22⟩⟩, ⟨⟨check23, check24⟩, ⟨check25, ⟨check26, check27⟩⟩⟩⟩, ⟨⟨⟨check28, check29⟩, ⟨check30, ⟨check31, check32⟩⟩⟩, ⟨⟨check33, check34⟩, ⟨check35, ⟨check36, check37⟩⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Waves.aliasMode
#print axioms Waves.stencil
#print axioms Waves.twoGrids
#print axioms Waves.separate
#print axioms Waves.shear
#print axioms Waves.mass
#print axioms Waves.conserved
