-- Rational projections, interval and polynomial certificates.
-- Compilation of the observations and model classes is external.
import PhysicsCAS.Probes

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 : ℝ, (1 : ℝ) * z0 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 ≤ (-1 : ℝ) →
  (0 : ℝ) ≤ (-1 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 h0 h1
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h1

def claim1 : Prop :=
  (1 : ℝ) ≤ (1 : ℝ) * (3656/7715 : ℝ) * (1 : ℝ) * (1 : ℝ) / ((0 : ℝ) + (3656/7715 : ℝ)) ∧
  (1 : ℝ) * (3656/7715 : ℝ) * (1 : ℝ) * (1 : ℝ) / ((0 : ℝ) + (3656/7715 : ℝ)) ≤ (1 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  (3931/10000 : ℝ) ≤ (1 : ℝ) * (3656/7715 : ℝ) * (1 : ℝ) * (1 : ℝ) / ((3/5 : ℝ) + (3656/7715 : ℝ)) ∧
  (1 : ℝ) * (3656/7715 : ℝ) * (1 : ℝ) * (1 : ℝ) / ((3/5 : ℝ) + (3656/7715 : ℝ)) ≤ (5711/10000 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  (3029/10000 : ℝ) ≤ (1 : ℝ) * (3656/7715 : ℝ) * (1 : ℝ) * (1 : ℝ) / ((3/4 : ℝ) + (3656/7715 : ℝ)) ∧
  (1 : ℝ) * (3656/7715 : ℝ) * (1 : ℝ) * (1 : ℝ) / ((3/4 : ℝ) + (3656/7715 : ℝ)) ≤ (4221/10000 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  (2871/10000 : ℝ) ≤ (1 : ℝ) * (3656/7715 : ℝ) * (1 : ℝ) * (1 : ℝ) / ((1 : ℝ) + (3656/7715 : ℝ)) ∧
  (1 : ℝ) * (3656/7715 : ℝ) * (1 : ℝ) * (1 : ℝ) / ((1 : ℝ) + (3656/7715 : ℝ)) ≤ (701/2000 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  (2157/10000 : ℝ) ≤ (1 : ℝ) * (3656/7715 : ℝ) * (1 : ℝ) * (1 : ℝ) / ((8/5 : ℝ) + (3656/7715 : ℝ)) ∧
  (1 : ℝ) * (3656/7715 : ℝ) * (1 : ℝ) * (1 : ℝ) / ((8/5 : ℝ) + (3656/7715 : ℝ)) ≤ (1261/5000 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  (457/2000 : ℝ) ≤ (1 : ℝ) * (3656/7715 : ℝ) * (1 : ℝ) * (1 : ℝ) / ((8/5 : ℝ) + (3656/7715 : ℝ)) ∧
  (1 : ℝ) * (3656/7715 : ℝ) * (1 : ℝ) * (1 : ℝ) / ((8/5 : ℝ) + (3656/7715 : ℝ)) ≤ (531/2000 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (1547/10000 : ℝ) ≤ (1 : ℝ) * (3656/7715 : ℝ) * (1 : ℝ) * (1 : ℝ) / ((49/20 : ℝ) + (3656/7715 : ℝ)) ∧
  (1 : ℝ) * (3656/7715 : ℝ) * (1 : ℝ) * (1 : ℝ) / ((49/20 : ℝ) + (3656/7715 : ℝ)) ≤ (367/2000 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z0 + (-1/20 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (457/2000 : ℝ) * z0 + (15081/40000 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (-21/20 : ℝ) * z1 ≤ (-1 : ℝ) →
  (-1 : ℝ) * z0 ≤ (-13081/45484 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  intro z0 z1 z2 h0 h1 h2
  linear_combination (10500/11371 : ℝ) * h0 + (10500/11371 : ℝ) * h1 + (13081/45484 : ℝ) * h2

def claim9 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1 : ℝ) * z0 + (1/20 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1261/5000 : ℝ) * z0 + (-41613/100000 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (1 : ℝ) * z0 + (21/20 : ℝ) * z1 ≤ (1 : ℝ) →
  (1 : ℝ) * z0 ≤ (36613/115132 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  intro z0 z1 z2 h0 h1 h2
  linear_combination (26250/28783 : ℝ) * h0 + (26250/28783 : ℝ) * h1 + (36613/115132 : ℝ) * h2

def claim10 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1 : ℝ) * z0 + (1/20 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1261/5000 : ℝ) * z0 + (-41613/100000 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (-21/20 : ℝ) * z1 ≤ (-1 : ℝ) →
  (-1 : ℝ) * z1 ≤ (-18695/28783 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  intro z0 z1 z2 h0 h1 h2
  linear_combination (25000/28783 : ℝ) * h0 + (25000/28783 : ℝ) * h1 + (18695/28783 : ℝ) * h2

def claim11 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z0 + (-1/20 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (457/2000 : ℝ) * z0 + (15081/40000 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (1 : ℝ) * z0 + (21/20 : ℝ) * z1 ≤ (1 : ℝ) →
  (1 : ℝ) * z1 ≤ (7715/11371 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  intro z0 z1 z2 h0 h1 h2
  linear_combination (10000/11371 : ℝ) * h0 + (10000/11371 : ℝ) * h1 + (7715/11371 : ℝ) * h2

def claim12 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1 : ℝ) * z0 + (1/20 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (457/2000 : ℝ) * z0 + (15081/40000 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (-13/20 : ℝ) * z1 ≤ (-1 : ℝ) →
  (-1 : ℝ) * z2 ≤ (-3656/8285 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  intro z0 z1 z2 h0 h1 h2
  linear_combination (457/1657 : ℝ) * h0 + (1200/1657 : ℝ) * h1 + (3656/8285 : ℝ) * h2

def claim13 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z0 + (-1/20 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1261/5000 : ℝ) * z0 + (-41613/100000 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (1 : ℝ) * z0 + (13/20 : ℝ) * z1 ≤ (1 : ℝ) →
  (1 : ℝ) * z2 ≤ (10088/21305 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  intro z0 z1 z2 h0 h1 h2
  linear_combination (1261/4261 : ℝ) * h0 + (3000/4261 : ℝ) * h1 + (10088/21305 : ℝ) * h2

def claim14 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1 : ℝ) * z0 + (1/20 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (457/2000 : ℝ) * z0 + (15081/40000 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (-4/5 : ℝ) * z1 ≤ (-1 : ℝ) →
  (-1 : ℝ) * z2 ≤ (-14624/37769 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  intro z0 z1 z2 h0 h1 h2
  linear_combination (7769/37769 : ℝ) * h0 + (30000/37769 : ℝ) * h1 + (14624/37769 : ℝ) * h2

def claim15 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z0 + (-1/20 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1261/5000 : ℝ) * z0 + (-41613/100000 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (1 : ℝ) * z0 + (4/5 : ℝ) * z1 ≤ (1 : ℝ) →
  (1 : ℝ) * z2 ≤ (40352/96437 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  intro z0 z1 z2 h0 h1 h2
  linear_combination (21437/96437 : ℝ) * h0 + (75000/96437 : ℝ) * h1 + (40352/96437 : ℝ) * h2

def claim16 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1 : ℝ) * z0 + (1/20 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (457/2000 : ℝ) * z0 + (15081/40000 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (-21/20 : ℝ) * z1 ≤ (-1 : ℝ) →
  (-1 : ℝ) * z2 ≤ (-3656/11371 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  intro z0 z1 z2 h0 h1 h2
  linear_combination (1371/11371 : ℝ) * h0 + (10000/11371 : ℝ) * h1 + (3656/11371 : ℝ) * h2

def claim17 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z0 + (-1/20 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1261/5000 : ℝ) * z0 + (-41613/100000 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (1 : ℝ) * z0 + (21/20 : ℝ) * z1 ≤ (1 : ℝ) →
  (1 : ℝ) * z2 ≤ (10088/28783 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  intro z0 z1 z2 h0 h1 h2
  linear_combination (3783/28783 : ℝ) * h0 + (25000/28783 : ℝ) * h1 + (10088/28783 : ℝ) * h2

def claim18 : Prop :=
  ∀ z0 z1 z2 : ℝ, (457/2000 : ℝ) * z0 + (15081/40000 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (-33/20 : ℝ) * z1 ≤ (-1 : ℝ) →
  (-1 : ℝ) * z2 ≤ (-457/2000 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  intro z0 z1 z2 h0 h1
  linear_combination (1 : ℝ) * h0 + (457/2000 : ℝ) * h1

def claim19 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1261/5000 : ℝ) * z0 + (-41613/100000 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (1 : ℝ) * z0 + (33/20 : ℝ) * z1 ≤ (1 : ℝ) →
  (1 : ℝ) * z2 ≤ (1261/5000 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  intro z0 z1 z2 h0 h1
  linear_combination (1 : ℝ) * h0 + (1261/5000 : ℝ) * h1

def claim20 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z0 + (-1/20 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (457/2000 : ℝ) * z0 + (15081/40000 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (-5/2 : ℝ) * z1 ≤ (-1 : ℝ) →
  (-1 : ℝ) * z2 ≤ (-14624/90231 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  intro z0 z1 z2 h0 h1 h2
  linear_combination (7769/90231 : ℝ) * h0 + (98000/90231 : ℝ) * h1 + (14624/90231 : ℝ) * h2

def claim21 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1 : ℝ) * z0 + (1/20 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1261/5000 : ℝ) * z0 + (-41613/100000 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (1 : ℝ) * z0 + (5/2 : ℝ) * z1 ≤ (1 : ℝ) →
  (1 : ℝ) * z2 ≤ (40352/223563 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  intro z0 z1 z2 h0 h1 h2
  linear_combination (21437/223563 : ℝ) * h0 + (245000/223563 : ℝ) * h1 + (40352/223563 : ℝ) * h2

def claim22 : Prop :=
  ∀ t : ℝ, (0 : ℝ) ≤ t → t ≤ (3/5 : ℝ) →
  0 ≤ (0 : ℝ)*t*t+(0 : ℝ)*t+(0 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim23 : Prop :=
  ∀ t : ℝ, (3/5 : ℝ) ≤ t → t ≤ (3/4 : ℝ) →
  0 ≤ (0 : ℝ)*t*t+(0 : ℝ)*t+(0 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim24 : Prop :=
  ∀ t : ℝ, (3/4 : ℝ) ≤ t → t ≤ (1 : ℝ) →
  0 ≤ (0 : ℝ)*t*t+(0 : ℝ)*t+(0 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim25 : Prop :=
  ∀ t : ℝ, (1 : ℝ) ≤ t → t ≤ (8/5 : ℝ) →
  0 ≤ (0 : ℝ)*t*t+(0 : ℝ)*t+(0 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim26 : Prop :=
  ∀ t : ℝ, (8/5 : ℝ) ≤ t → t ≤ (49/20 : ℝ) →
  0 ≤ (0 : ℝ)*t*t+(0 : ℝ)*t+(0 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim27 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, (-1 : ℝ) * z1 ≤ (-3931/10000 : ℝ) →
  (1 : ℝ) * z1 + (-1 : ℝ) * z7 ≤ (0 : ℝ) →
  (-1 : ℝ) * z7 ≤ (-3931/10000 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  intro z0 z1 z2 z3 z4 z5 z6 z7 h0 h1
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h1

def claim28 : Prop :=
  ∀ t : ℝ, (0 : ℝ) ≤ t → t ≤ (3/5 : ℝ) →
  0 ≤ (0 : ℝ)*t*t+(1/5 : ℝ)*t+(0 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim29 : Prop :=
  ∀ t : ℝ, (3/5 : ℝ) ≤ t → t ≤ (3/4 : ℝ) →
  0 ≤ (0 : ℝ)*t*t+(-4/5 : ℝ)*t+(3/5 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim30 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, (1 : ℝ) * z2 ≤ (4221/10000 : ℝ) →
  (-4/5 : ℝ) * z2 + (1 : ℝ) * z7 ≤ (1/5 : ℝ) →
  (1 : ℝ) * z7 ≤ (6721/12500 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  intro z0 z1 z2 z3 z4 z5 z6 z7 h0 h1
  linear_combination (4/5 : ℝ) * h0 + (1 : ℝ) * h1

def claim31 : Prop :=
  ∀ t : ℝ, (0 : ℝ) ≤ t → t ≤ (3/5 : ℝ) →
  0 ≤ (5/6 : ℝ)*t*t+(416929/87942900000 : ℝ)*t+(0 : ℝ)

private theorem check31 : claim31 := by
  unfold claim31
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim32 : Prop :=
  ∀ t : ℝ, (3/5 : ℝ) ≤ t → t ≤ (3/4 : ℝ) →
  0 ≤ (0 : ℝ)*t*t+(-8793904357/29314300000 : ℝ)*t+(3517679/7328575 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim33 : Prop :=
  ∀ t : ℝ, (3/4 : ℝ) ≤ t → t ≤ (1 : ℝ) →
  0 ≤ (0 : ℝ)*t*t+(-8793904357/29314300000 : ℝ)*t+(3517679/7328575 : ℝ)

private theorem check33 : claim33 := by
  unfold claim33
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim34 : Prop :=
  ∀ t : ℝ, (1 : ℝ) ≤ t → t ≤ (8/5 : ℝ) →
  0 ≤ (0 : ℝ)*t*t+(-8793904357/29314300000 : ℝ)*t+(3517679/7328575 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim35 : Prop :=
  ∀ t : ℝ, (8/5 : ℝ) ≤ t → t ≤ (49/20 : ℝ) →
  0 ≤ (0 : ℝ)*t*t+(1/100000 : ℝ)*t+(0 : ℝ)

private theorem check35 : claim35 := by
  unfold claim35
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim36 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, (-1 : ℝ) * z1 ≤ (-3931/10000 : ℝ) →
  (1 : ℝ) * z4 ≤ (1261/5000 : ℝ) →
  (11432503/8794290 : ℝ) * z1 + (-3517679/11725720 : ℝ) * z4 + (-1 : ℝ) * z7 ≤ (416929/87942900000 : ℝ) →
  (-1 : ℝ) * z7 ≤ (-25524708357/58628600000 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  intro z0 z1 z2 z3 z4 z5 z6 z7 h0 h1 h2
  linear_combination (11432503/8794290 : ℝ) * h0 + (3517679/11725720 : ℝ) * h1 + (1 : ℝ) * h2

def claim37 : Prop :=
  ∀ t : ℝ, (0 : ℝ) ≤ t → t ≤ (3/5 : ℝ) →
  0 ≤ (-5/6 : ℝ)*t*t+(3/5 : ℝ)*t+(0 : ℝ)

private theorem check37 : claim37 := by
  unfold claim37
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim38 : Prop :=
  ∀ t : ℝ, (3/5 : ℝ) ≤ t → t ≤ (3/4 : ℝ) →
  0 ≤ (0 : ℝ)*t*t+(-2/5 : ℝ)*t+(3/10 : ℝ)

private theorem check38 : claim38 := by
  unfold claim38
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim39 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, (1 : ℝ) * z2 ≤ (4221/10000 : ℝ) →
  (-2/5 : ℝ) * z2 + (1 : ℝ) * z7 ≤ (3/5 : ℝ) →
  (1 : ℝ) * z7 ≤ (19221/25000 : ℝ)

private theorem check39 : claim39 := by
  unfold claim39
  intro z0 z1 z2 z3 z4 z5 z6 z7 h0 h1
  linear_combination (2/5 : ℝ) * h0 + (1 : ℝ) * h1

def claim40 : Prop :=
  ∀ t : ℝ, (3/4 : ℝ) ≤ t → t ≤ (1 : ℝ) →
  0 ≤ (0 : ℝ)*t*t+(1 : ℝ)*t+(-3/4 : ℝ)

private theorem check40 : claim40 := by
  unfold claim40
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim41 : Prop :=
  ∀ t : ℝ, (1 : ℝ) ≤ t → t ≤ (8/5 : ℝ) →
  0 ≤ (0 : ℝ)*t*t+(-5/29 : ℝ)*t+(49/116 : ℝ)

private theorem check41 : claim41 := by
  unfold claim41
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim42 : Prop :=
  ∀ t : ℝ, (8/5 : ℝ) ≤ t → t ≤ (49/20 : ℝ) →
  0 ≤ (0 : ℝ)*t*t+(-5/29 : ℝ)*t+(49/116 : ℝ)

private theorem check42 : claim42 := by
  unfold claim42
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim43 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, (-1 : ℝ) * z3 ≤ (-2871/10000 : ℝ) →
  (1 : ℝ) * z6 ≤ (367/2000 : ℝ) →
  (34/29 : ℝ) * z3 + (-5/29 : ℝ) * z6 + (-1 : ℝ) * z7 ≤ (0 : ℝ) →
  (-1 : ℝ) * z7 ≤ (-88439/290000 : ℝ)

private theorem check43 : claim43 := by
  unfold claim43
  intro z0 z1 z2 z3 z4 z5 z6 z7 h0 h1 h2
  linear_combination (34/29 : ℝ) * h0 + (5/29 : ℝ) * h1 + (1 : ℝ) * h2

def claim44 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, (1 : ℝ) * z2 ≤ (4221/10000 : ℝ) →
  (-1 : ℝ) * z2 + (1 : ℝ) * z7 ≤ (0 : ℝ) →
  (1 : ℝ) * z7 ≤ (4221/10000 : ℝ)

private theorem check44 : claim44 := by
  unfold claim44
  intro z0 z1 z2 z3 z4 z5 z6 z7 h0 h1
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h1

def claim45 : Prop :=
  ∀ t : ℝ, (0 : ℝ) ≤ t → t ≤ (3/5 : ℝ) →
  0 ≤ (2/3 : ℝ)*t*t+(3530347/453034700000 : ℝ)*t+(0 : ℝ)

private theorem check45 : claim45 := by
  unfold claim45
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim46 : Prop :=
  ∀ t : ℝ, (3/5 : ℝ) ≤ t → t ≤ (3/4 : ℝ) →
  0 ≤ (2/3 : ℝ)*t*t+(-554962377153/453034700000 : ℝ)*t+(665959089/906069400 : ℝ)

private theorem check46 : claim46 := by
  unfold claim46
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim47 : Prop :=
  ∀ t : ℝ, (3/4 : ℝ) ≤ t → t ≤ (1 : ℝ) →
  0 ≤ (0 : ℝ)*t*t+(-101927677153/453034700000 : ℝ)*t+(40772883/113258675 : ℝ)

private theorem check47 : claim47 := by
  unfold claim47
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim48 : Prop :=
  ∀ t : ℝ, (1 : ℝ) ≤ t → t ≤ (8/5 : ℝ) →
  0 ≤ (0 : ℝ)*t*t+(-101927677153/453034700000 : ℝ)*t+(40772883/113258675 : ℝ)

private theorem check48 : claim48 := by
  unfold claim48
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim49 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, (-1 : ℝ) * z1 ≤ (-3931/10000 : ℝ) →
  (1 : ℝ) * z4 ≤ (1261/5000 : ℝ) →
  (221986363/181213880 : ℝ) * z1 + (-40772883/181213880 : ℝ) * z4 + (-1 : ℝ) * z7 ≤ (3530347/453034700000 : ℝ) →
  (-1 : ℝ) * z7 ≤ (-769785060639/1812138800000 : ℝ)

private theorem check49 : claim49 := by
  unfold claim49
  intro z0 z1 z2 z3 z4 z5 z6 z7 h0 h1 h2
  linear_combination (221986363/181213880 : ℝ) * h0 + (40772883/181213880 : ℝ) * h1 + (1 : ℝ) * h2

def claim50 : Prop :=
  ∀ t : ℝ, (0 : ℝ) ≤ t → t ≤ (3/5 : ℝ) →
  0 ≤ (-2/3 : ℝ)*t*t+(1/2 : ℝ)*t+(0 : ℝ)

private theorem check50 : claim50 := by
  unfold claim50
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim51 : Prop :=
  ∀ t : ℝ, (3/5 : ℝ) ≤ t → t ≤ (3/4 : ℝ) →
  0 ≤ (-2/3 : ℝ)*t*t+(1/2 : ℝ)*t+(0 : ℝ)

private theorem check51 : claim51 := by
  unfold claim51
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim52 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, (1 : ℝ) * z2 ≤ (4221/10000 : ℝ) →
  (-1/2 : ℝ) * z2 + (1 : ℝ) * z7 ≤ (1/2 : ℝ) →
  (1 : ℝ) * z7 ≤ (14221/20000 : ℝ)

private theorem check52 : claim52 := by
  unfold claim52
  intro z0 z1 z2 z3 z4 z5 z6 z7 h0 h1
  linear_combination (1/2 : ℝ) * h0 + (1 : ℝ) * h1

def claim53 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, (-1 : ℝ) * z3 ≤ (-2871/10000 : ℝ) →
  (1 : ℝ) * z3 + (-1 : ℝ) * z7 ≤ (0 : ℝ) →
  (-1 : ℝ) * z7 ≤ (-2871/10000 : ℝ)

private theorem check53 : claim53 := by
  unfold claim53
  intro z0 z1 z2 z3 z4 z5 z6 z7 h0 h1
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h1

def claim54 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, (1 : ℝ) * z3 ≤ (701/2000 : ℝ) →
  (-1 : ℝ) * z3 + (1 : ℝ) * z7 ≤ (0 : ℝ) →
  (1 : ℝ) * z7 ≤ (701/2000 : ℝ)

private theorem check54 : claim54 := by
  unfold claim54
  intro z0 z1 z2 z3 z4 z5 z6 z7 h0 h1
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h1

def claim55 : Prop :=
  ∀ t : ℝ, (0 : ℝ) ≤ t → t ≤ (3/5 : ℝ) →
  0 ≤ (1/2 : ℝ)*t*t+(756927/448192700000 : ℝ)*t+(0 : ℝ)

private theorem check55 : claim55 := by
  unfold claim55
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim56 : Prop :=
  ∀ t : ℝ, (3/5 : ℝ) ≤ t → t ≤ (3/4 : ℝ) →
  0 ≤ (1/2 : ℝ)*t*t+(-493005253073/448192700000 : ℝ)*t+(147901803/224096350 : ℝ)

private theorem check56 : claim56 := by
  unfold claim56
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim57 : Prop :=
  ∀ t : ℝ, (3/4 : ℝ) ≤ t → t ≤ (1 : ℝ) →
  0 ≤ (1/2 : ℝ)*t*t+(-493005253073/448192700000 : ℝ)*t+(147901803/224096350 : ℝ)

private theorem check57 : claim57 := by
  unfold claim57
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim58 : Prop :=
  ∀ t : ℝ, (1 : ℝ) ≤ t → t ≤ (8/5 : ℝ) →
  0 ≤ (0 : ℝ)*t*t+(-44812553073/448192700000 : ℝ)*t+(17926814/112048175 : ℝ)

private theorem check58 : claim58 := by
  unfold claim58
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim59 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, (-1 : ℝ) * z1 ≤ (-3931/10000 : ℝ) →
  (1 : ℝ) * z4 ≤ (1261/5000 : ℝ) →
  (49300601/44819270 : ℝ) * z1 + (-8963407/89638540 : ℝ) * z4 + (-1 : ℝ) * z7 ≤ (756927/448192700000 : ℝ) →
  (-1 : ℝ) * z7 ≤ (-182497049377/448192700000 : ℝ)

private theorem check59 : claim59 := by
  unfold claim59
  intro z0 z1 z2 z3 z4 z5 z6 z7 h0 h1 h2
  linear_combination (49300601/44819270 : ℝ) * h0 + (8963407/89638540 : ℝ) * h1 + (1 : ℝ) * h2

def claim60 : Prop :=
  ∀ t : ℝ, (0 : ℝ) ≤ t → t ≤ (3/5 : ℝ) →
  0 ≤ (-1/2 : ℝ)*t*t+(3/8 : ℝ)*t+(0 : ℝ)

private theorem check60 : claim60 := by
  unfold claim60
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim61 : Prop :=
  ∀ t : ℝ, (3/5 : ℝ) ≤ t → t ≤ (3/4 : ℝ) →
  0 ≤ (-1/2 : ℝ)*t*t+(3/8 : ℝ)*t+(0 : ℝ)

private theorem check61 : claim61 := by
  unfold claim61
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim62 : Prop :=
  ∀ t : ℝ, (3/4 : ℝ) ≤ t → t ≤ (1 : ℝ) →
  0 ≤ (-1/2 : ℝ)*t*t+(7/8 : ℝ)*t+(-3/8 : ℝ)

private theorem check62 : claim62 := by
  unfold claim62
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim63 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, (1 : ℝ) * z2 ≤ (4221/10000 : ℝ) →
  (1 : ℝ) * z3 ≤ (701/2000 : ℝ) →
  (-1/2 : ℝ) * z2 + (-1/8 : ℝ) * z3 + (1 : ℝ) * z7 ≤ (3/8 : ℝ) →
  (1 : ℝ) * z7 ≤ (50389/80000 : ℝ)

private theorem check63 : claim63 := by
  unfold claim63
  intro z0 z1 z2 z3 z4 z5 z6 z7 h0 h1 h2
  linear_combination (1/2 : ℝ) * h0 + (1/8 : ℝ) * h1 + (1 : ℝ) * h2

def claim64 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, (-1 : ℝ) * z5 ≤ (-457/2000 : ℝ) →
  (1 : ℝ) * z5 + (-1 : ℝ) * z7 ≤ (0 : ℝ) →
  (-1 : ℝ) * z7 ≤ (-457/2000 : ℝ)

private theorem check64 : claim64 := by
  unfold claim64
  intro z0 z1 z2 z3 z4 z5 z6 z7 h0 h1
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h1

def claim65 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, (1 : ℝ) * z4 ≤ (1261/5000 : ℝ) →
  (-1 : ℝ) * z4 + (1 : ℝ) * z7 ≤ (0 : ℝ) →
  (1 : ℝ) * z7 ≤ (1261/5000 : ℝ)

private theorem check65 : claim65 := by
  unfold claim65
  intro z0 z1 z2 z3 z4 z5 z6 z7 h0 h1
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h1

def claim66 : Prop :=
  ∀ t : ℝ, (0 : ℝ) ≤ t → t ≤ (3/5 : ℝ) →
  0 ≤ (5/16 : ℝ)*t*t+(2960921/346092100000 : ℝ)*t+(0 : ℝ)

private theorem check66 : claim66 := by
  unfold claim66
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim67 : Prop :=
  ∀ t : ℝ, (3/5 : ℝ) ≤ t → t ≤ (3/4 : ℝ) →
  0 ≤ (5/16 : ℝ)*t*t+(-5479755426496706893499531/7306346338442670359400000 : ℝ)*t+(350708347805814269645/779343609433884838336 : ℝ)

private theorem check67 : claim67 := by
  unfold claim67
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim68 : Prop :=
  ∀ t : ℝ, (3/4 : ℝ) ≤ t → t ≤ (1 : ℝ) →
  0 ≤ (5/16 : ℝ)*t*t+(-5479755426496706893499531/7306346338442670359400000 : ℝ)*t+(350708347805814269645/779343609433884838336 : ℝ)

private theorem check68 : claim68 := by
  unfold claim68
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim69 : Prop :=
  ∀ t : ℝ, (1 : ℝ) ≤ t → t ≤ (5479755426496706893499531/4566466461526668974625000 : ℝ) →
  0 ≤ (5/16 : ℝ)*t*t+(-5479755426496706893499531/7306346338442670359400000 : ℝ)*t+(350708347805814269645/779343609433884838336 : ℝ)

private theorem check69 : claim69 := by
  unfold claim69
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim70 : Prop :=
  ∀ t : ℝ, (5479755426496706893499531/4566466461526668974625000 : ℝ) ≤ t → t ≤ (8/5 : ℝ) →
  0 ≤ (5/16 : ℝ)*t*t+(-5479755426496706893499531/7306346338442670359400000 : ℝ)*t+(350708347805814269645/779343609433884838336 : ℝ)

private theorem check70 : claim70 := by
  unfold claim70
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim71 : Prop :=
  ∀ t : ℝ, (8/5 : ℝ) ≤ t → t ≤ (49/20 : ℝ) →
  0 ≤ (0 : ℝ)*t*t+(-3651801435536221904188201/62103943876762698054900000 : ℝ)*t+(4090713171971988274909/28390374343662947682240 : ℝ)

private theorem check71 : claim71 := by
  unfold claim71
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim72 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, (-1 : ℝ) * z1 ≤ (-3931/10000 : ℝ) →
  (-1 : ℝ) * z5 ≤ (-457/2000 : ℝ) →
  (1 : ℝ) * z6 ≤ (367/2000 : ℝ) →
  (1753541739029071348225/2338030828301654515008 : ℝ) * z1 + (12273807479729223273179/39746524081128126755136 : ℝ) * z5 + (-584387595995998324987/9936631020282031688784 : ℝ) * z6 + (-1 : ℝ) * z7 ≤ (2960921/346092100000 : ℝ) →
  (-1 : ℝ) * z7 ≤ (-352341946242862810674414991/993663102028203168878400000 : ℝ)

private theorem check72 : claim72 := by
  unfold claim72
  intro z0 z1 z2 z3 z4 z5 z6 z7 h0 h1 h2 h3
  linear_combination (1753541739029071348225/2338030828301654515008 : ℝ) * h0 + (12273807479729223273179/39746524081128126755136 : ℝ) * h1 + (584387595995998324987/9936631020282031688784 : ℝ) * h2 + (1 : ℝ) * h3

def claim73 : Prop :=
  ∀ t : ℝ, (0 : ℝ) ≤ t → t ≤ (3/5 : ℝ) →
  0 ≤ (-5/16 : ℝ)*t*t+(15/64 : ℝ)*t+(0 : ℝ)

private theorem check73 : claim73 := by
  unfold claim73
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim74 : Prop :=
  ∀ t : ℝ, (3/5 : ℝ) ≤ t → t ≤ (3/4 : ℝ) →
  0 ≤ (-5/16 : ℝ)*t*t+(15/64 : ℝ)*t+(0 : ℝ)

private theorem check74 : claim74 := by
  unfold claim74
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim75 : Prop :=
  ∀ t : ℝ, (3/4 : ℝ) ≤ t → t ≤ (1 : ℝ) →
  0 ≤ (-5/16 : ℝ)*t*t+(35/64 : ℝ)*t+(-15/64 : ℝ)

private theorem check75 : claim75 := by
  unfold claim75
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim76 : Prop :=
  ∀ t : ℝ, (1 : ℝ) ≤ t → t ≤ (8/5 : ℝ) →
  0 ≤ (-5/16 : ℝ)*t*t+(13/16 : ℝ)*t+(-1/2 : ℝ)

private theorem check76 : claim76 := by
  unfold claim76
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim77 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, (1 : ℝ) * z2 ≤ (4221/10000 : ℝ) →
  (1 : ℝ) * z3 ≤ (701/2000 : ℝ) →
  (1 : ℝ) * z4 ≤ (1261/5000 : ℝ) →
  (-5/16 : ℝ) * z2 + (-17/64 : ℝ) * z3 + (-3/16 : ℝ) * z4 + (1 : ℝ) * z7 ≤ (15/64 : ℝ) →
  (1 : ℝ) * z7 ≤ (324269/640000 : ℝ)

private theorem check77 : claim77 := by
  unfold claim77
  intro z0 z1 z2 z3 z4 z5 z6 z7 h0 h1 h2 h3
  linear_combination (5/16 : ℝ) * h0 + (17/64 : ℝ) * h1 + (3/16 : ℝ) * h2 + (1 : ℝ) * h3

def claim78 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, (-1 : ℝ) * z6 ≤ (-1547/10000 : ℝ) →
  (1 : ℝ) * z6 + (-1 : ℝ) * z7 ≤ (0 : ℝ) →
  (-1 : ℝ) * z7 ≤ (-1547/10000 : ℝ)

private theorem check78 : claim78 := by
  unfold claim78
  intro z0 z1 z2 z3 z4 z5 z6 z7 h0 h1
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h1

def claim79 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, (1 : ℝ) * z6 ≤ (367/2000 : ℝ) →
  (-1 : ℝ) * z6 + (1 : ℝ) * z7 ≤ (0 : ℝ) →
  (1 : ℝ) * z7 ≤ (367/2000 : ℝ)

private theorem check79 : claim79 := by
  unfold claim79
  intro z0 z1 z2 z3 z4 z5 z6 z7 h0 h1
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h1

def claim80 : Prop :=
  ∀ t : ℝ, (0 : ℝ) ≤ t → t ≤ (3/5 : ℝ) →
  0 ≤ (10/49 : ℝ)*t*t+(4491393/889139300000 : ℝ)*t+(0 : ℝ)

private theorem check80 : claim80 := by
  unfold claim80
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim81 : Prop :=
  ∀ t : ℝ, (3/5 : ℝ) ≤ t → t ≤ (3/4 : ℝ) →
  0 ≤ (10/49 : ℝ)*t*t+(-17438566676454681156848677/36175196527825551132300000 : ℝ)*t+(124562495797345818314/430657101521732751575 : ℝ)

private theorem check81 : claim81 := by
  unfold claim81
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim82 : Prop :=
  ∀ t : ℝ, (3/4 : ℝ) ≤ t → t ≤ (1 : ℝ) →
  0 ≤ (10/49 : ℝ)*t*t+(-17438566676454681156848677/36175196527825551132300000 : ℝ)*t+(124562495797345818314/430657101521732751575 : ℝ)

private theorem check82 : claim82 := by
  unfold claim82
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim83 : Prop :=
  ∀ t : ℝ, (1 : ℝ) ≤ t → t ≤ (17438566676454681156848677/14765386337887980054000000 : ℝ) →
  0 ≤ (10/49 : ℝ)*t*t+(-17438566676454681156848677/36175196527825551132300000 : ℝ)*t+(124562495797345818314/430657101521732751575 : ℝ)

private theorem check83 : claim83 := by
  unfold claim83
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim84 : Prop :=
  ∀ t : ℝ, (17438566676454681156848677/14765386337887980054000000 : ℝ) ≤ t → t ≤ (8/5 : ℝ) →
  0 ≤ (10/49 : ℝ)*t*t+(-17438566676454681156848677/36175196527825551132300000 : ℝ)*t+(124562495797345818314/430657101521732751575 : ℝ)

private theorem check84 : claim84 := by
  unfold claim84
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim85 : Prop :=
  ∀ t : ℝ, (8/5 : ℝ) ≤ t → t ≤ (166390193702544341461/81371268884022000000 : ℝ) →
  0 ≤ (10/49 : ℝ)*t*t+(-166390193702544341461/199359608765853900000 : ℝ)*t+(1701218887700210/1993596087658539 : ℝ)

private theorem check85 : claim85 := by
  unfold claim85
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim86 : Prop :=
  ∀ t : ℝ, (166390193702544341461/81371268884022000000 : ℝ) ≤ t → t ≤ (49/20 : ℝ) →
  0 ≤ (10/49 : ℝ)*t*t+(-166390193702544341461/199359608765853900000 : ℝ)*t+(1701218887700210/1993596087658539 : ℝ)

private theorem check86 : claim86 := by
  unfold claim86
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim87 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, (-1 : ℝ) * z1 ≤ (-3931/10000 : ℝ) →
  (-1 : ℝ) * z5 ≤ (-457/2000 : ℝ) →
  (-1 : ℝ) * z6 ≤ (-1547/10000 : ℝ) →
  (124562495797345818314/258394260913039650945 : ℝ) * z1 + (637704935111395370582/1808759826391277556615 : ℝ) * z5 + (329674214672219/1993596087658539 : ℝ) * z6 + (-1 : ℝ) * z7 ≤ (4491393/889139300000 : ℝ) →
  (-1 : ℝ) * z7 ≤ (-10694742817739860964035103/36175196527825551132300000 : ℝ)

private theorem check87 : claim87 := by
  unfold claim87
  intro z0 z1 z2 z3 z4 z5 z6 z7 h0 h1 h2 h3
  linear_combination (124562495797345818314/258394260913039650945 : ℝ) * h0 + (637704935111395370582/1808759826391277556615 : ℝ) * h1 + (329674214672219/1993596087658539 : ℝ) * h2 + (1 : ℝ) * h3

def claim88 : Prop :=
  ∀ t : ℝ, (0 : ℝ) ≤ t → t ≤ (3/5 : ℝ) →
  0 ≤ (-10/49 : ℝ)*t*t+(15/98 : ℝ)*t+(0 : ℝ)

private theorem check88 : claim88 := by
  unfold claim88
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim89 : Prop :=
  ∀ t : ℝ, (3/5 : ℝ) ≤ t → t ≤ (3/4 : ℝ) →
  0 ≤ (-10/49 : ℝ)*t*t+(15/98 : ℝ)*t+(0 : ℝ)

private theorem check89 : claim89 := by
  unfold claim89
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim90 : Prop :=
  ∀ t : ℝ, (3/4 : ℝ) ≤ t → t ≤ (1 : ℝ) →
  0 ≤ (-10/49 : ℝ)*t*t+(5/14 : ℝ)*t+(-15/98 : ℝ)

private theorem check90 : claim90 := by
  unfold claim90
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim91 : Prop :=
  ∀ t : ℝ, (1 : ℝ) ≤ t → t ≤ (8/5 : ℝ) →
  0 ≤ (-10/49 : ℝ)*t*t+(26/49 : ℝ)*t+(-16/49 : ℝ)

private theorem check91 : claim91 := by
  unfold claim91
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim92 : Prop :=
  ∀ t : ℝ, (8/5 : ℝ) ≤ t → t ≤ (49/20 : ℝ) →
  0 ≤ (-10/49 : ℝ)*t*t+(81/98 : ℝ)*t+(-4/5 : ℝ)

private theorem check92 : claim92 := by
  unfold claim92
  intro t hl hr
  apply Probes.segment hl hr <;> norm_num

def claim93 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, (1 : ℝ) * z2 ≤ (4221/10000 : ℝ) →
  (1 : ℝ) * z3 ≤ (701/2000 : ℝ) →
  (1 : ℝ) * z4 ≤ (1261/5000 : ℝ) →
  (1 : ℝ) * z6 ≤ (367/2000 : ℝ) →
  (-10/49 : ℝ) * z2 + (-17/98 : ℝ) * z3 + (-29/98 : ℝ) * z4 + (-17/98 : ℝ) * z6 + (1 : ℝ) * z7 ≤ (15/98 : ℝ) →
  (1 : ℝ) * z7 ≤ (199169/490000 : ℝ)

private theorem check93 : claim93 := by
  unfold claim93
  intro z0 z1 z2 z3 z4 z5 z6 z7 h0 h1 h2 h3 h4
  linear_combination (10/49 : ℝ) * h0 + (17/98 : ℝ) * h1 + (29/98 : ℝ) * h2 + (17/98 : ℝ) * h3 + (1 : ℝ) * h4

def claim94 : Prop :=
  ∀ a b c k : ℝ, a ∈ Set.Icc (0:ℝ) 1 → b ∈ Set.Icc (0:ℝ) 1 → c ∈ Set.Icc (0:ℝ) 1 →
  (((33/64 : ℝ) + (1053/32960 : ℝ)*a)*((18496/15625 : ℝ) + (46289/250000 : ℝ)*b)*(((18496/15625 : ℝ) + (46289/250000 : ℝ)*b)+(3/4 : ℝ))*(((2401/1600 : ℝ) + (23347/125000 : ℝ)*c)+(3/4 : ℝ))^2 + (1-((33/64 : ℝ) + (1053/32960 : ℝ)*a))*((2401/1600 : ℝ) + (23347/125000 : ℝ)*c)*(((2401/1600 : ℝ) + (23347/125000 : ℝ)*c)+(3/4 : ℝ))*(((18496/15625 : ℝ) + (46289/250000 : ℝ)*b)+(3/4 : ℝ))^2 - (4221/10000 : ℝ)*(((18496/15625 : ℝ) + (46289/250000 : ℝ)*b)+(3/4 : ℝ))^2*(((2401/1600 : ℝ) + (23347/125000 : ℝ)*c)+(3/4 : ℝ))^2) ≤ k*((3/4 : ℝ)*(((33/64 : ℝ) + (1053/32960 : ℝ)*a)*((18496/15625 : ℝ) + (46289/250000 : ℝ)*b)*(((2401/1600 : ℝ) + (23347/125000 : ℝ)*c)+(3/4 : ℝ))^2 + (1-((33/64 : ℝ) + (1053/32960 : ℝ)*a))*((2401/1600 : ℝ) + (23347/125000 : ℝ)*c)*(((18496/15625 : ℝ) + (46289/250000 : ℝ)*b)+(3/4 : ℝ))^2)) →
  k*((8/5 : ℝ)*(((33/64 : ℝ) + (1053/32960 : ℝ)*a)*((18496/15625 : ℝ) + (46289/250000 : ℝ)*b)*(((2401/1600 : ℝ) + (23347/125000 : ℝ)*c)+(8/5 : ℝ))^2 + (1-((33/64 : ℝ) + (1053/32960 : ℝ)*a))*((2401/1600 : ℝ) + (23347/125000 : ℝ)*c)*(((18496/15625 : ℝ) + (46289/250000 : ℝ)*b)+(8/5 : ℝ))^2)) ≤ (((33/64 : ℝ) + (1053/32960 : ℝ)*a)*((18496/15625 : ℝ) + (46289/250000 : ℝ)*b)*(((18496/15625 : ℝ) + (46289/250000 : ℝ)*b)+(8/5 : ℝ))*(((2401/1600 : ℝ) + (23347/125000 : ℝ)*c)+(8/5 : ℝ))^2 + (1-((33/64 : ℝ) + (1053/32960 : ℝ)*a))*((2401/1600 : ℝ) + (23347/125000 : ℝ)*c)*(((2401/1600 : ℝ) + (23347/125000 : ℝ)*c)+(8/5 : ℝ))*(((18496/15625 : ℝ) + (46289/250000 : ℝ)*b)+(8/5 : ℝ))^2 - (457/2000 : ℝ)*(((18496/15625 : ℝ) + (46289/250000 : ℝ)*b)+(8/5 : ℝ))^2*(((2401/1600 : ℝ) + (23347/125000 : ℝ)*c)+(8/5 : ℝ))^2) → False

private theorem check94 : claim94 := by
  unfold claim94
  intro a b c k ha hb hc h1 h2
  have ha0 := ha.1
  have ha1 := ha.2
  have hb0 := hb.1
  have hc0 := hc.1
  have hw : 0 ≤ 1-((33/64 : ℝ) + (1053/32960 : ℝ)*a) := by linarith
  have hu : 0 ≤ ((3/4 : ℝ)*(((33/64 : ℝ) + (1053/32960 : ℝ)*a)*((18496/15625 : ℝ) + (46289/250000 : ℝ)*b)*(((2401/1600 : ℝ) + (23347/125000 : ℝ)*c)+(3/4 : ℝ))^2 + (1-((33/64 : ℝ) + (1053/32960 : ℝ)*a))*((2401/1600 : ℝ) + (23347/125000 : ℝ)*c)*(((18496/15625 : ℝ) + (46289/250000 : ℝ)*b)+(3/4 : ℝ))^2)) := by positivity
  have hv : 0 ≤ ((8/5 : ℝ)*(((33/64 : ℝ) + (1053/32960 : ℝ)*a)*((18496/15625 : ℝ) + (46289/250000 : ℝ)*b)*(((2401/1600 : ℝ) + (23347/125000 : ℝ)*c)+(8/5 : ℝ))^2 + (1-((33/64 : ℝ) + (1053/32960 : ℝ)*a))*((2401/1600 : ℝ) + (23347/125000 : ℝ)*c)*(((18496/15625 : ℝ) + (46289/250000 : ℝ)*b)+(8/5 : ℝ))^2)) := by positivity
  refine Probes.incompatible hu hv ?_ h1 h2
  have gap : 0 < (632064737427203518778639053792914204028137662854579/331531250000000000000000000000000000000000000000000 : ℝ) := by norm_num
  linear_combination gap +
    (6061347685921462736839981962993/26522500000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 2 4 1).1 +
    (623347573302669809018409075819/339488000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 2 4 0).1 +
    (3057190356741523699302276110739/13261250000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 2 3 2).2 +
    (421234528742819555056693272644031/53045000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 2 3 1).1 +
    (117616038459230198162868921117621/1357952000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 2 3 0).1 +
    (1541969436774273667774422440697/6630625000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 2 2 3).2 +
    (1152703026973535493680106511358457/53045000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 2 2 2).2 +
    (61463571751419286482084883427620947/424360000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 2 2 1).2 +
    (1469520338937477493809580258590549/5431808000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 2 2 0).1 +
    (777730355816046303042395401131/3315312500000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 2 1 4).1 +
    (69413541873592064595172850657169/6630625000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 2 1 3).1 +
    (2601226710353149556193061294540311/106090000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 2 1 2).2 +
    (461145752602706845703040284630299527/424360000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 2 1 1).2 +
    (37455510619983130714162685778607989/21727232000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 2 1 0).2 +
    (4855669226616202155571567131/3237609863281250000000000000000000 : ℝ) * (Probes.monomial ha hb hc 2 0 4).1 +
    (1095264514824868320427043471169/12950439453125000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 2 0 3).1 +
    (11233301969988033285523832109711/12950439453125000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 2 0 2).1 +
    (1858435111747423772867769926285799/828828125000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 2 0 1).1 +
    (36240300981124618229082859185909/21218000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 2 0 0).1 +
    (4257530203028836553678430519558647114637/50292968750000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 4 3).2 +
    (921726725546614765671026188574753670813/643750000000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 4 2).2 +
    (56054866781625101725071641281123592079/8240000000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 4 1).2 +
    (647110980816664271214402728644858119/105472000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 4 0).2 +
    (2147390473981167167550180763035186203751/25146484375000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 3 4).1 +
    (29145810630300519690772640183807463032973/50292968750000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 3 3).1 +
    (40010116188381457177366373884854128992029/1287500000000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 3 2).1 +
    (5179335663640871479329086522853697793541/8240000000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 3 1).1 +
    (1306854349922882137282290402953685116679/421888000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 3 0).1 +
    (25012149871910082576135654415282131753/24557113647460937500000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 2 4).1 +
    (73562478303037557692822035492808648769717/3143310546875000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 2 3).2 +
    (6308884222317741110547702042113456813733/40234375000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 2 2).2 +
    (2454186254543287364959855873180415061561/515000000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 2 1).1 +
    (220050310530621316319476225889074611921/6592000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 2 0).1 +
    (314840513838207383452288403216234393913/98228454589843750000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 1 4).1 +
    (97557846411000756632946411276868866609717/196456909179687500000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 1 3).2 +
    (39465033108082072839219376594503186139341/5029296875000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 1 2).2 +
    (745886511298603454044278680329225752189/32187500000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 1 1).2 +
    (88869623507340182231746434395315050809/1648000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 1 0).1 +
    (112772620892148491568372157594547721/95926225185394287109375000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 0 4).1 +
    (775518042579317095280512525563845522421/383704900741577148437500000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 0 3).2 +
    (21369956313881319909438003528266328663/613927841186523437500000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 0 2).2 +
    (10962662763017424823785226952636825907/62866210937500000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 0 1).2 +
    (330788645363732380425924011615398329/1609375000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 1 0 0).2 +
    (125340395340829946024721126406759791599/97656250000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 4 3).1 +
    (27135354693205183034949488932400155551/1250000000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 4 2).1 +
    (809703200610117779703265359236724933/16000000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 4 1).1 +
    (67389675881256499567931745888403987/204800000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 4 0).2 +
    (67297137361233159097014211946971647411/48828125000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 3 4).1 +
    (14099379573819040404192172997925120354129/97656250000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 3 3).1 +
    (7113358540666389902022731678647472496417/2500000000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 3 2).1 +
    (308530780042679127690507364278021809193/16000000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 3 1).1 +
    (32836585579070312977007130490188870867/819200000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 3 0).1 +
    (783856548692338770192285466005992733/47683715820312500000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 2 4).1 +
    (13641979617881664968619714350670786959759/6103515625000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 2 3).1 +
    (3616967287766576929644996516385737623391/78125000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 2 2).1 +
    (326475695666323550017822950046186063653/1000000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 2 1).1 +
    (9054896697050541169114608135518531933/12800000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 2 0).1 +
    (3576834817016028830681487148189663389/381469726562500000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 1 4).2 +
    (7980175927814846823554712198493253706393/762939453125000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 1 3).1 +
    (4654883982646824166913189863169817526689/19531250000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 1 2).1 +
    (208597082349642812510542562406592011681/125000000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 1 1).1 +
    (21157028774652043816785611971056162339/6400000000000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 1 0).1 +
    (138467584541793013592392296952791213/372529029846191406250000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 0 4).2 +
    (15914089416678201592805679007990340009/1490116119384765625000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 0 3).1 +
    (756316201642461171367290659948168127/2384185791015625000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 0 2).1 +
    (494114947482554502143168613338847903/244140625000000000000000000000000000 : ℝ) * (Probes.monomial ha hb hc 0 0 1).1

def claim95 : Prop :=
  (17417550296750352114750000/83421804679345403067621679 : ℝ) * (3/2 : ℝ) + (-5358139449172439524397691952500000000/85724670705139913404211062213229672479 : ℝ) * (1 : ℝ) ≤ (250507138204704651/811808017308790000 : ℝ) ∧
  (-17417550296750352114750000/83421804679345403067621679 : ℝ) * (3/2 : ℝ) + (5358139449172439524397691952500000000/85724670705139913404211062213229672479 : ℝ) * (1 : ℝ) ≤ (-106005311123740031/811808017308790000 : ℝ) ∧
  (25094713320253008893437500/111074855073969433674996679 : ℝ) * (3/2 : ℝ) + (-10347611740351296130302057738281250000/131707372918748531414966869719556359979 : ℝ) * (1 : ℝ) ≤ (328062314680895009/936745085433790000 : ℝ) ∧
  (-25094713320253008893437500/111074855073969433674996679 : ℝ) * (3/2 : ℝ) + (10347611740351296130302057738281250000/131707372918748531414966869719556359979 : ℝ) * (1 : ℝ) ≤ (-216402300497187241/936745085433790000 : ℝ) ∧
  (41546455390759720191250000/171719102115679111770621679 : ℝ) * (3/2 : ℝ) + (-25413845199947211402924144312500000000/253171239469705809091647859144684172479 : ℝ) * (1 : ℝ) ≤ (347699493682936391/1164723532308790000 : ℝ) ∧
  (-41546455390759720191250000/171719102115679111770621679 : ℝ) * (3/2 : ℝ) + (25413845199947211402924144312500000000/253171239469705809091647859144684172479 : ℝ) * (1 : ℝ) ≤ (-54771204346911821/232944706461758000 : ℝ) ∧
  (2107416028082397394000000/8487489477662192598471871 : ℝ) * (3/2 : ℝ) + (-366411608374098979742874080000000000/2781988482469930616683720327345090153 : ℝ) * (1 : ℝ) ≤ (65686944858790571/258942400686970000 : ℝ) ∧
  (-2107416028082397394000000/8487489477662192598471871 : ℝ) * (3/2 : ℝ) + (366411608374098979742874080000000000/2781988482469930616683720327345090153 : ℝ) * (1 : ℝ) ≤ (-28117773616858083/129471200343485000 : ℝ) ∧
  (2107416028082397394000000/8487489477662192598471871 : ℝ) * (3/2 : ℝ) + (-366411608374098979742874080000000000/2781988482469930616683720327345090153 : ℝ) * (1 : ℝ) ≤ (12474496425999471/51788480137394000 : ℝ) ∧
  (-2107416028082397394000000/8487489477662192598471871 : ℝ) * (3/2 : ℝ) + (366411608374098979742874080000000000/2781988482469930616683720327345090153 : ℝ) * (1 : ℝ) ≤ (-10558322660915893/51788480137394000 : ℝ) ∧
  (-1 : ℝ) * (3/2 : ℝ) + (0 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) ∧
  (0 : ℝ) * (3/2 : ℝ) + (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) ∧
  (1 : ℝ) * (3/2 : ℝ) + (-1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ)

private theorem check95 : claim95 := by
  unfold claim95
  norm_num

def claim96 : Prop :=
  ∀ z0 z1 : ℝ, (2107416028082397394000000/8487489477662192598471871 : ℝ) * z0 + (-366411608374098979742874080000000000/2781988482469930616683720327345090153 : ℝ) * z1 ≤ (12474496425999471/51788480137394000 : ℝ) →
  (1 : ℝ) * z1 ≤ (1 : ℝ) →
  (1 : ℝ) * z0 ≤ (2073040395922946548384828217609474106079/1381517381159126500678152247484000000000 : ℝ)

private theorem check96 : claim96 := by
  unfold claim96
  intro z0 z1 h0 h1
  linear_combination (8487489477662192598471871/2107416028082397394000000 : ℝ) * h0 + (183205804187049489871437040000/345379345289781625169538061871 : ℝ) * h1

def claim97 : Prop :=
  ∀ z0 z1 : ℝ, (-25094713320253008893437500/111074855073969433674996679 : ℝ) * z0 + (10347611740351296130302057738281250000/131707372918748531414966869719556359979 : ℝ) * z1 ≤ (-216402300497187241/936745085433790000 : ℝ) →
  (2107416028082397394000000/8487489477662192598471871 : ℝ) * z0 + (-366411608374098979742874080000000000/2781988482469930616683720327345090153 : ℝ) * z1 ≤ (12474496425999471/51788480137394000 : ℝ) →
  (-1 : ℝ) * z0 ≤ (-269731955276717190417982658537358424925545033400963394494202642029417/240338675902129169517551886736187149176447588392092590108900000000000 : ℝ)

private theorem check97 : claim97 := by
  unfold claim97
  intro z0 z1 h0 h1
  linear_combination (2412955517294294828845729752349495810684444920324782518427422216/187764590548538413685587411512646210294099678431322336022578125 : ℝ) * h0 + (2456485263592784216287444048389252816155900345573954705842095831/320451567869505559356735848981582865568596784522790120145200000 : ℝ) * h1

def claim98 : Prop :=
  ∀ z0 z1 : ℝ, (1 : ℝ) * z1 ≤ (1 : ℝ) →
  (1 : ℝ) * z1 ≤ (1 : ℝ)

private theorem check98 : claim98 := by
  unfold claim98
  intro z0 z1 h0
  linear_combination (1 : ℝ) * h0

def claim99 : Prop :=
  ∀ z0 z1 : ℝ, (-25094713320253008893437500/111074855073969433674996679 : ℝ) * z0 + (10347611740351296130302057738281250000/131707372918748531414966869719556359979 : ℝ) * z1 ≤ (-216402300497187241/936745085433790000 : ℝ) →
  (2107416028082397394000000/8487489477662192598471871 : ℝ) * z0 + (-366411608374098979742874080000000000/2781988482469930616683720327345090153 : ℝ) * z1 ≤ (12474496425999471/51788480137394000 : ℝ) →
  (-1 : ℝ) * z1 ≤ (-172392744422420582023399313818146820148740389591225178271061748140469927/600846689755322923793879716840467872941118970980231475272250000000000000 : ℝ)

private theorem check99 : claim99 := by
  unfold claim99
  intro z0 z1 h0 h1
  linear_combination (45489006228514482571018535798999016503548610362728928451791250260709/1877645905485384136855874115126462102940996784313223360225781250000 : ℝ) * h0 + (88299983405107690880380624468809873455034065305967305030106205055709/4005644598368819491959198112269785819607459806534876501815000000000 : ℝ) * h1

def claim100 : Prop :=
  ∀ z0 z1 : ℝ, (-2107416028082397394000000/8487489477662192598471871 : ℝ) * z0 + (366411608374098979742874080000000000/2781988482469930616683720327345090153 : ℝ) * z1 ≤ (-28117773616858083/129471200343485000 : ℝ) →
  (1 : ℝ) * z1 ≤ (1 : ℝ) →
  (-9598229439602111600687500/41461325357399208728249877 : ℝ) * z0 + (7621106193900255770380327310781250000/52024971712336969980000468889592444259 : ℝ) * z1 ≤ (-10489976620352667617757027011805974077799565599503483467458500056369271/58672165448902373757314212656862952232426003485086286882470075913760000 : ℝ)

private theorem check100 : claim100 := by
  unfold claim100
  intro z0 z1 h0 h1
  linear_combination (16499214455252740409347668801311834372506939/17696458046323488816135108981407270895315552 : ℝ) * h0 + (8687705768941192507288594455950372981585708946118799769218750000/366701034055639835983213829105393451452662521781789293015437974461 : ℝ) * h1

def claim101 : Prop :=
  ∀ z0 z1 : ℝ, (-25094713320253008893437500/111074855073969433674996679 : ℝ) * z0 + (10347611740351296130302057738281250000/131707372918748531414966869719556359979 : ℝ) * z1 ≤ (-216402300497187241/936745085433790000 : ℝ) →
  (2107416028082397394000000/8487489477662192598471871 : ℝ) * z0 + (-366411608374098979742874080000000000/2781988482469930616683720327345090153 : ℝ) * z1 ≤ (12474496425999471/51788480137394000 : ℝ) →
  (9598229439602111600687500/41461325357399208728249877 : ℝ) * z0 + (-7621106193900255770380327310781250000/52024971712336969980000468889592444259 : ℝ) * z1 ≤ (1281430783391246972546226523698420180701673466564133613298283849562361787014524280186222715087374289/5884053089500608491074244346096895460594404291495158769091542442868885064697305349655791995202400000 : ℝ)

private theorem check101 : claim101 := by
  unfold claim101
  intro z0 z1 h0 h1
  linear_combination (267186943963766991434318433642288914797498843610066154257223298445974692160288768173575867431/465510529232643076825494014722855653528038314200566358314204307188994071574153904244920252785 : ℝ) * h0 + (722273158661315563949184526945980080292962089202432811082993214133956989164862856831251429931/496544564514819281947193615704379363763240868480604115535151261001593676345764164527914936304 : ℝ) * h1

def claim102 : Prop :=
  (4036181809477/11014207496977 : ℝ) + (-9598229439602111600687500/41461325357399208728249877 : ℝ) * (3/2 : ℝ) + (7621106193900255770380327310781250000/52024971712336969980000468889592444259 : ℝ) * (1 : ℝ) = (8620232789413824675115229421867913009/52024971712336969980000468889592444259 : ℝ)

private theorem check102 : claim102 := by
  unfold claim102
  norm_num

def claim103 : Prop :=
  ∀ u : ℝ, (1000000/1687401 : ℝ) ≤ u → u ≤ (15625/18496 : ℝ) →
  ((1+((8/5 : ℝ)*u))^2-(3/2 : ℝ)*((8/5 : ℝ)*u)*(1+((8/5 : ℝ)*u))+(1 : ℝ)*((8/5 : ℝ)*u)^2)/(1+((8/5 : ℝ)*u))^3 ≤ (2304770587719565633514571005053/5709999205095581554927071005053 : ℝ) - (1382520838760713137032391707712/5709999205095581554927071005053 : ℝ)*u

private theorem check103 : claim103 := by
  unfold claim103
  intro u hl hr
  have pos : 0 < (1+((8/5 : ℝ)*u)) := by linarith
  apply (div_le_iff₀ (pow_pos pos 3)).mpr
  have hq : 0 ≤ (707850669445485126160584554348544/713749900636947694365883875631625 : ℝ)*u*u+(1164645279183639477911652204816384/713749900636947694365883875631625 : ℝ)*u+(34008883288895365518998140123392/28549996025477907774635355025265 : ℝ) := by
    apply Probes.segment hl hr <;> norm_num
  linear_combination mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)) hq

def claim104 : Prop :=
  ∀ u y : ℝ, (457/2000 : ℝ) ≤ y → y ≤ (2304770587719565633514571005053/5709999205095581554927071005053 : ℝ) - (1382520838760713137032391707712/5709999205095581554927071005053 : ℝ)*u → (730086322383412203/1250000000000000000 : ℝ) * u ≤ (486741624733615086904793241817699295663192157231379/1152100698967260947526993089760000000000000000000000 : ℝ)

private theorem check104 : claim104 := by
  unfold claim104
  intro u y h1 h2
  linear_combination (1389597440153480056747230665950913994483598287253/576050349483630473763496544880000000000000000000 : ℝ) * h1 + (1389597440153480056747230665950913994483598287253/576050349483630473763496544880000000000000000000 : ℝ) * h2

def claim105 : Prop :=
  (148516457313376320/693217022830727119 : ℝ) * (10/7 : ℝ) + (-4364771610100917800131200/64936710173182372188594289 : ℝ) * (1 : ℝ) ≤ (21778582917381/74002800490000 : ℝ) ∧
  (-148516457313376320/693217022830727119 : ℝ) * (10/7 : ℝ) + (4364771610100917800131200/64936710173182372188594289 : ℝ) * (1 : ℝ) ≤ (-8606084430161/74002800490000 : ℝ) ∧
  (3445910213321276400/14963435883942685399 : ℝ) * (10/7 : ℝ) + (-544651304067844233513120000/6512285696888241881710505341 : ℝ) * (1 : ℝ) ≤ (115119775150631/343818474610000 : ℝ) ∧
  (-3445910213321276400/14963435883942685399 : ℝ) * (10/7 : ℝ) + (544651304067844233513120000/6512285696888241881710505341 : ℝ) * (1 : ℝ) ≤ (-74136612977119/343818474610000 : ℝ) ∧
  (359789633735627200/1472338591548280639 : ℝ) * (10/7 : ℝ) + (-21181501335982476555920000/201000897993957753616959319 : ℝ) * (1 : ℝ) ≤ (30429582584111/107849315590000 : ℝ) ∧
  (-359789633735627200/1472338591548280639 : ℝ) * (10/7 : ℝ) + (21181501335982476555920000/201000897993957753616959319 : ℝ) * (1 : ℝ) ≤ (-4718387195141/21569863118000 : ℝ) ∧
  (14191202023265680/57475692336584071 : ℝ) * (10/7 : ℝ) + (-209356283932678502779600/1550289377939911673967947 : ℝ) * (1 : ℝ) ≤ (5051124338329/21308636030000 : ℝ) ∧
  (-14191202023265680/57475692336584071 : ℝ) * (10/7 : ℝ) + (209356283932678502779600/1550289377939911673967947 : ℝ) * (1 : ℝ) ≤ (-2136679561617/10654318015000 : ℝ) ∧
  (14191202023265680/57475692336584071 : ℝ) * (10/7 : ℝ) + (-209356283932678502779600/1550289377939911673967947 : ℝ) * (1 : ℝ) ≤ (955674759429/4261727206000 : ℝ) ∧
  (-14191202023265680/57475692336584071 : ℝ) * (10/7 : ℝ) + (209356283932678502779600/1550289377939911673967947 : ℝ) * (1 : ℝ) ≤ (-797990852807/4261727206000 : ℝ) ∧
  (1710988098473360/7534122763975551 : ℝ) * (10/7 : ℝ) + (-10826792920522805766400/73575884732560106718537 : ℝ) * (1 : ℝ) ≤ (1515152524669/7714892730000 : ℝ) ∧
  (-1710988098473360/7534122763975551 : ℝ) * (10/7 : ℝ) + (10826792920522805766400/73575884732560106718537 : ℝ) * (1 : ℝ) ≤ (-258592722809/1542978546000 : ℝ) ∧
  (-38995654654722219733982967/219268924000000000000000000 : ℝ) * (10/7 : ℝ) + (0 : ℝ) * (1 : ℝ) ≤ (-55509251589277780266017033/219268924000000000000000000 : ℝ) ∧
  (38995654654722219733982967/219268924000000000000000000 : ℝ) * (10/7 : ℝ) + (0 : ℝ) * (1 : ℝ) ≤ (59017554373277780266017033/219268924000000000000000000 : ℝ) ∧
  (-1 : ℝ) * (10/7 : ℝ) + (0 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) ∧
  (0 : ℝ) * (10/7 : ℝ) + (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) ∧
  (1 : ℝ) * (10/7 : ℝ) + (-1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ)

private theorem check105 : claim105 := by
  unfold claim105
  norm_num

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 ∧ claim4 ∧ claim5 ∧ claim6 ∧ claim7 ∧ claim8 ∧ claim9 ∧ claim10 ∧ claim11 ∧ claim12 ∧ claim13 ∧ claim14 ∧ claim15 ∧ claim16 ∧ claim17 ∧ claim18 ∧ claim19 ∧ claim20 ∧ claim21 ∧ claim22 ∧ claim23 ∧ claim24 ∧ claim25 ∧ claim26 ∧ claim27 ∧ claim28 ∧ claim29 ∧ claim30 ∧ claim31 ∧ claim32 ∧ claim33 ∧ claim34 ∧ claim35 ∧ claim36 ∧ claim37 ∧ claim38 ∧ claim39 ∧ claim40 ∧ claim41 ∧ claim42 ∧ claim43 ∧ claim44 ∧ claim45 ∧ claim46 ∧ claim47 ∧ claim48 ∧ claim49 ∧ claim50 ∧ claim51 ∧ claim52 ∧ claim53 ∧ claim54 ∧ claim55 ∧ claim56 ∧ claim57 ∧ claim58 ∧ claim59 ∧ claim60 ∧ claim61 ∧ claim62 ∧ claim63 ∧ claim64 ∧ claim65 ∧ claim66 ∧ claim67 ∧ claim68 ∧ claim69 ∧ claim70 ∧ claim71 ∧ claim72 ∧ claim73 ∧ claim74 ∧ claim75 ∧ claim76 ∧ claim77 ∧ claim78 ∧ claim79 ∧ claim80 ∧ claim81 ∧ claim82 ∧ claim83 ∧ claim84 ∧ claim85 ∧ claim86 ∧ claim87 ∧ claim88 ∧ claim89 ∧ claim90 ∧ claim91 ∧ claim92 ∧ claim93 ∧ claim94 ∧ claim95 ∧ claim96 ∧ claim97 ∧ claim98 ∧ claim99 ∧ claim100 ∧ claim101 ∧ claim102 ∧ claim103 ∧ claim104 ∧ claim105 :=
  ⟨check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14, check15, check16, check17, check18, check19, check20, check21, check22, check23, check24, check25, check26, check27, check28, check29, check30, check31, check32, check33, check34, check35, check36, check37, check38, check39, check40, check41, check42, check43, check44, check45, check46, check47, check48, check49, check50, check51, check52, check53, check54, check55, check56, check57, check58, check59, check60, check61, check62, check63, check64, check65, check66, check67, check68, check69, check70, check71, check72, check73, check74, check75, check76, check77, check78, check79, check80, check81, check82, check83, check84, check85, check86, check87, check88, check89, check90, check91, check92, check93, check94, check95, check96, check97, check98, check99, check100, check101, check102, check103, check104, check105⟩

end Generated
#print axioms Generated.constraints
