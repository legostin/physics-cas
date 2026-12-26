-- Polynomial identities, observation bounds and common-source reconstructions.
-- Differentiation, kernel completeness, compilation and plan enumeration are external.
import PhysicsCAS.Orbit

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ x0 x1 x2 x3 : ℝ, (0 : ℝ) = 0

private theorem check0 : claim0 := by
  unfold claim0
  intro x0 x1 x2 x3
  ring

def claim1 : Prop :=
  ∀ x0 x1 x2 x3 : ℝ, ((-1 : ℝ) * x1) * ((2 : ℝ) * x3 * x0) + x3 * ((2 : ℝ) * x0 * x1) = 0

private theorem check1 : claim1 := by
  unfold claim1
  intro x0 x1 x2 x3
  ring

def claim2 : Prop :=
  ∀ x0 x1 x2 x3 : ℝ, (((-1 : ℝ) * x2) * ((-1 : ℝ) * x0)) - (x2 * x0) = (0 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro x0 x1 x2 x3
  ring

def claim3 : Prop :=
  ∀ x0 x1 x2 x3 : ℝ, (((-1 : ℝ) * x0) * (((-1 : ℝ) * x2) + ((-1 : ℝ) * x0))) - (x0 * (x2 + x0)) = (0 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro x0 x1 x2 x3
  ring

def claim4 : Prop :=
  ∀ x0 x1 x2 x3 : ℝ, (((-1 : ℝ) * x0) * (((-1 : ℝ) * x2) + ((2 : ℝ) * x3 * ((-1 : ℝ) * x1)))) - (x0 * (x2 + ((2 : ℝ) * x3 * x1))) = (0 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro x0 x1 x2 x3
  ring

def claim5 : Prop :=
  ∀ x0 x1 x2 x3 : ℝ, (((-1 : ℝ) * x2) * ((-1 : ℝ) * x1)) - (x2 * x1) = (0 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  intro x0 x1 x2 x3
  ring

def claim6 : Prop :=
  ∀ x0 x1 x2 x3 : ℝ, ((2 : ℝ) * x3 * ((-1 : ℝ) * x2) * ((-1 : ℝ) * x1)) - ((2 : ℝ) * x3 * x2 * x1) = (0 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  intro x0 x1 x2 x3
  ring

def claim7 : Prop :=
  ∀ x0 x1 x2 x3 : ℝ, (x2 * x0) - (x2 * x0) = (0 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  intro x0 x1 x2 x3
  ring

def claim8 : Prop :=
  ∀ x0 x1 x2 x3 : ℝ, (x0 * (x2 + x0)) - (x0 * (x2 + x0)) = (0 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  intro x0 x1 x2 x3
  ring

def claim9 : Prop :=
  ∀ x0 x1 x2 x3 : ℝ, (x0 * (x2 + ((2 : ℝ) * ((-1 : ℝ) * x3) * ((-1 : ℝ) * x1)))) - (x0 * (x2 + ((2 : ℝ) * x3 * x1))) = (0 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  intro x0 x1 x2 x3
  ring

def claim10 : Prop :=
  ∀ x0 x1 x2 x3 : ℝ, (x2 * ((-1 : ℝ) * x1)) - (x2 * x1) = ((-2 : ℝ) * x2 * x1)

private theorem check10 : claim10 := by
  unfold claim10
  intro x0 x1 x2 x3
  ring

def claim11 : Prop :=
  ∀ x0 x1 x2 x3 : ℝ, ((2 : ℝ) * ((-1 : ℝ) * x3) * x2 * ((-1 : ℝ) * x1)) - ((2 : ℝ) * x3 * x2 * x1) = (0 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  intro x0 x1 x2 x3
  ring

def claim12 : Prop :=
  (0 : ℝ) + ((0 : ℝ)) = (0 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  ((0 : ℝ)) = (0 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  ((1 : ℝ) * (1 : ℝ)) = (1 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  ∀ x0 x1 x2 x3 : ℝ, ((2 : ℝ) * x3) * (x2 * x1) = ((2 : ℝ) * x3 * x2 * x1)

private theorem check15 : claim15 := by
  unfold claim15
  intro x0 x1 x2 x3
  ring

def claim16 : Prop :=
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  (1 : ℝ) * (2 : ℝ) + (-2 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  (-1 : ℝ) * (2 : ℝ) + (2 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  (1 : ℝ) * (2 : ℝ) + (-3 : ℝ) * (2/3 : ℝ) ≤ (0 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  (-1 : ℝ) * (2 : ℝ) + (3 : ℝ) * (2/3 : ℝ) ≤ (0 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  (1 : ℝ) * (2 : ℝ) + (-5 : ℝ) * (2/5 : ℝ) ≤ (0 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  (-1 : ℝ) * (2 : ℝ) + (5 : ℝ) * (2/5 : ℝ) ≤ (0 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1 : ℝ) * z3 ≤ (-1 : ℝ) →
  (-1 : ℝ) * z3 ≤ (-1 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  intro z0 z1 z2 z3 z4 z5 h0
  linear_combination (1 : ℝ) * h0

def claim25 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1 : ℝ) * z3 ≤ (1 : ℝ) →
  (1 : ℝ) * z3 ≤ (1 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  intro z0 z1 z2 z3 z4 z5 h0
  linear_combination (1 : ℝ) * h0

def claim26 : Prop :=
  (1 : ℝ) * (2/3 : ℝ) ≤ (2/3 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

def claim27 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1 : ℝ) * z3 ≤ (-1 : ℝ) →
  (-1 : ℝ) * z0 + (2 : ℝ) * z3 ≤ (0 : ℝ) →
  (1 : ℝ) * z0 + (-3 : ℝ) * z4 ≤ (0 : ℝ) →
  (-1 : ℝ) * z4 ≤ (-2/3 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (2/3 : ℝ) * h0 + (1/3 : ℝ) * h1 + (1/3 : ℝ) * h2

def claim28 : Prop :=
  (-1 : ℝ) * (2/3 : ℝ) ≤ (-2/3 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1 : ℝ) * z3 ≤ (1 : ℝ) →
  (1 : ℝ) * z0 + (-2 : ℝ) * z3 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (3 : ℝ) * z4 ≤ (0 : ℝ) →
  (1 : ℝ) * z4 ≤ (2/3 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (2/3 : ℝ) * h0 + (1/3 : ℝ) * h1 + (1/3 : ℝ) * h2

def claim30 : Prop :=
  (1 : ℝ) * (2/5 : ℝ) ≤ (2/5 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1 : ℝ) * z3 ≤ (-1 : ℝ) →
  (-1 : ℝ) * z0 + (2 : ℝ) * z3 ≤ (0 : ℝ) →
  (1 : ℝ) * z0 + (-5 : ℝ) * z5 ≤ (0 : ℝ) →
  (-1 : ℝ) * z5 ≤ (-2/5 : ℝ)

private theorem check31 : claim31 := by
  unfold claim31
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (2/5 : ℝ) * h0 + (1/5 : ℝ) * h1 + (1/5 : ℝ) * h2

def claim32 : Prop :=
  (-1 : ℝ) * (2/5 : ℝ) ≤ (-2/5 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  norm_num

def claim33 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1 : ℝ) * z3 ≤ (1 : ℝ) →
  (1 : ℝ) * z0 + (-2 : ℝ) * z3 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (5 : ℝ) * z5 ≤ (0 : ℝ) →
  (1 : ℝ) * z5 ≤ (2/5 : ℝ)

private theorem check33 : claim33 := by
  unfold claim33
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (2/5 : ℝ) * h0 + (1/5 : ℝ) * h1 + (1/5 : ℝ) * h2

def claim34 : Prop :=
  (1 : ℝ) * (2 : ℝ) ≤ (2 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  norm_num

def claim35 : Prop :=
  (-1 : ℝ) * (2 : ℝ) ≤ (-2 : ℝ)

private theorem check35 : claim35 := by
  unfold claim35
  norm_num

def claim36 : Prop :=
  (-1 : ℝ) * (2 : ℝ) + (1/2 : ℝ) * (4 : ℝ) ≤ (0 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  norm_num

def claim37 : Prop :=
  (1 : ℝ) * (2 : ℝ) + (-1/2 : ℝ) * (4 : ℝ) ≤ (0 : ℝ)

private theorem check37 : claim37 := by
  unfold claim37
  norm_num

def claim38 : Prop :=
  (-2 : ℝ) * (3 : ℝ) + (3/2 : ℝ) * (4 : ℝ) ≤ (0 : ℝ)

private theorem check38 : claim38 := by
  unfold claim38
  norm_num

def claim39 : Prop :=
  (2 : ℝ) * (3 : ℝ) + (-3/2 : ℝ) * (4 : ℝ) ≤ (0 : ℝ)

private theorem check39 : claim39 := by
  unfold claim39
  norm_num

def claim40 : Prop :=
  (-1 : ℝ) * (4 : ℝ) ≤ (0 : ℝ)

private theorem check40 : claim40 := by
  unfold claim40
  norm_num

def claim41 : Prop :=
  (1 : ℝ) * (-3 : ℝ) + (-1 : ℝ) * (3 : ℝ) ≤ (0 : ℝ)

private theorem check41 : claim41 := by
  unfold claim41
  norm_num

def claim42 : Prop :=
  (1 : ℝ) * (-3 : ℝ) + (1 : ℝ) * (3 : ℝ) ≤ (0 : ℝ)

private theorem check42 : claim42 := by
  unfold claim42
  norm_num

def claim43 : Prop :=
  (-1 : ℝ) * (4 : ℝ) + (1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check43 : claim43 := by
  unfold claim43
  norm_num

def claim44 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, (1 : ℝ) * z4 ≤ (1 : ℝ) →
  (1 : ℝ) * z4 ≤ (1 : ℝ)

private theorem check44 : claim44 := by
  unfold claim44
  intro z0 z1 z2 z3 z4 h0
  linear_combination (1 : ℝ) * h0

def claim45 : Prop :=
  0 < (4 : ℝ)

private theorem check45 : claim45 := by
  unfold claim45
  norm_num

def claim46 : Prop :=
  (4 : ℝ) + ((0 : ℝ)) = (4 : ℝ) * (1 : ℝ)

private theorem check46 : claim46 := by
  unfold claim46
  norm_num

def claim47 : Prop :=
  (4 : ℝ) + ((1 : ℝ) * (2 : ℝ)) = (4 : ℝ) * (3/2 : ℝ)

private theorem check47 : claim47 := by
  unfold claim47
  norm_num

def claim48 : Prop :=
  (4 : ℝ) + ((2 : ℝ) * (3 : ℝ)) = (4 : ℝ) * (5/2 : ℝ)

private theorem check48 : claim48 := by
  unfold claim48
  norm_num

def claim49 : Prop :=
  |(-1 : ℝ)| ≤ 1

private theorem check49 : claim49 := by
  unfold claim49
  norm_num

def claim50 : Prop :=
  (3 : ℝ) = (-1 : ℝ) * ((1 : ℝ) * (-3 : ℝ))

private theorem check50 : claim50 := by
  unfold claim50
  norm_num

def claim51 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, (-1 : ℝ) * z0 ≤ (-2 : ℝ) →
  (1 : ℝ) * z0 + (-1/2 : ℝ) * z3 ≤ (0 : ℝ) →
  (-2 : ℝ) * z2 + (3/2 : ℝ) * z3 ≤ (0 : ℝ) →
  (1 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z1 ≤ (0 : ℝ) →
  (0 : ℝ) ≤ (-6/11 : ℝ)

private theorem check51 : claim51 := by
  unfold claim51
  intro z0 z1 z2 z3 z4 h0 h1 h2 h3 h4
  linear_combination (3/11 : ℝ) * h0 + (3/11 : ℝ) * h1 + (1/11 : ℝ) * h2 + (2/11 : ℝ) * h3 + (2/11 : ℝ) * h4

def claim52 : Prop :=
  (-6/11 : ℝ) < 0

private theorem check52 : claim52 := by
  unfold claim52
  norm_num

def claim53 : Prop :=
  (1 : ℝ) * (2/3 : ℝ) + (-2 : ℝ) * (1/3 : ℝ) ≤ (0 : ℝ)

private theorem check53 : claim53 := by
  unfold claim53
  norm_num

def claim54 : Prop :=
  (-1 : ℝ) * (2/3 : ℝ) + (2 : ℝ) * (1/3 : ℝ) ≤ (0 : ℝ)

private theorem check54 : claim54 := by
  unfold claim54
  norm_num

def claim55 : Prop :=
  (-1 : ℝ) * (2/3 : ℝ) + (1/2 : ℝ) * (4/3 : ℝ) ≤ (0 : ℝ)

private theorem check55 : claim55 := by
  unfold claim55
  norm_num

def claim56 : Prop :=
  (1 : ℝ) * (2/3 : ℝ) + (-1/2 : ℝ) * (4/3 : ℝ) ≤ (0 : ℝ)

private theorem check56 : claim56 := by
  unfold claim56
  norm_num

def claim57 : Prop :=
  (-2 : ℝ) * (1 : ℝ) + (3/2 : ℝ) * (4/3 : ℝ) ≤ (0 : ℝ)

private theorem check57 : claim57 := by
  unfold claim57
  norm_num

def claim58 : Prop :=
  (2 : ℝ) * (1 : ℝ) + (-3/2 : ℝ) * (4/3 : ℝ) ≤ (0 : ℝ)

private theorem check58 : claim58 := by
  unfold claim58
  norm_num

def claim59 : Prop :=
  (-1 : ℝ) * (4/3 : ℝ) ≤ (0 : ℝ)

private theorem check59 : claim59 := by
  unfold claim59
  norm_num

def claim60 : Prop :=
  (1 : ℝ) * (-1 : ℝ) + (-1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check60 : claim60 := by
  unfold claim60
  norm_num

def claim61 : Prop :=
  (1 : ℝ) * (-1 : ℝ) + (1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check61 : claim61 := by
  unfold claim61
  norm_num

def claim62 : Prop :=
  (-1 : ℝ) * (1/3 : ℝ) ≤ (0 : ℝ)

private theorem check62 : claim62 := by
  unfold claim62
  norm_num

def claim63 : Prop :=
  (-1 : ℝ) * (-1 : ℝ) ≤ (1 : ℝ)

private theorem check63 : claim63 := by
  unfold claim63
  norm_num

def claim64 : Prop :=
  (1 : ℝ) * (-1 : ℝ) ≤ (-1 : ℝ)

private theorem check64 : claim64 := by
  unfold claim64
  norm_num

def claim65 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, (1 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z1 ≤ (1 : ℝ) →
  (1 : ℝ) * z2 ≤ (1 : ℝ)

private theorem check65 : claim65 := by
  unfold claim65
  intro z0 z1 z2 z3 z4 h0 h1
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h1

def claim66 : Prop :=
  (0 : ℝ) ≤ (0 : ℝ)

private theorem check66 : claim66 := by
  unfold claim66
  norm_num

def claim67 : Prop :=
  (1 : ℝ) * (-1 : ℝ) ≤ (0 : ℝ)

private theorem check67 : claim67 := by
  unfold claim67
  norm_num

def claim68 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, (-2 : ℝ) * z2 + (3/2 : ℝ) * z3 ≤ (0 : ℝ) →
  (-1 : ℝ) * z3 ≤ (0 : ℝ) →
  (-1 : ℝ) * z2 ≤ (0 : ℝ)

private theorem check68 : claim68 := by
  unfold claim68
  intro z0 z1 z2 z3 z4 h0 h1
  linear_combination (1/2 : ℝ) * h0 + (3/4 : ℝ) * h1

def claim69 : Prop :=
  (0 : ℝ) ≤ (1 : ℝ)

private theorem check69 : claim69 := by
  unfold claim69
  norm_num

def claim70 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-2 : ℝ) * z2 + (3/2 : ℝ) * z3 ≤ (0 : ℝ) →
  (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z3 + (1 : ℝ) * z5 ≤ (0 : ℝ) →
  (1 : ℝ) * z5 ≤ (0 : ℝ)

private theorem check70 : claim70 := by
  unfold claim70
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2
  linear_combination (2/3 : ℝ) * h0 + (4/3 : ℝ) * h1 + (1 : ℝ) * h2

def claim71 : Prop :=
  (-1 : ℝ) * (-3 : ℝ) ≤ (3 : ℝ)

private theorem check71 : claim71 := by
  unfold claim71
  norm_num

def claim72 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-1 : ℝ) * z0 ≤ (-2 : ℝ) →
  (1 : ℝ) * z0 + (-1/2 : ℝ) * z3 ≤ (0 : ℝ) →
  (-2 : ℝ) * z2 + (3/2 : ℝ) * z3 ≤ (0 : ℝ) →
  (1 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (1 : ℝ) * z1 ≤ (-3 : ℝ)

private theorem check72 : claim72 := by
  unfold claim72
  intro z0 z1 z2 z3 h0 h1 h2 h3
  linear_combination (3/2 : ℝ) * h0 + (3/2 : ℝ) * h1 + (1/2 : ℝ) * h2 + (1 : ℝ) * h3

def claim73 : Prop :=
  (2 : ℝ) * (3 : ℝ) ≤ (6 : ℝ)

private theorem check73 : claim73 := by
  unfold claim73
  norm_num

def claim74 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-1 : ℝ) * z0 ≤ (-2 : ℝ) →
  (1 : ℝ) * z0 + (-1/2 : ℝ) * z3 ≤ (0 : ℝ) →
  (-2 : ℝ) * z2 + (3/2 : ℝ) * z3 ≤ (0 : ℝ) →
  (-2 : ℝ) * z2 ≤ (-6 : ℝ)

private theorem check74 : claim74 := by
  unfold claim74
  intro z0 z1 z2 z3 h0 h1 h2
  linear_combination (3 : ℝ) * h0 + (3 : ℝ) * h1 + (1 : ℝ) * h2

def claim75 : Prop :=
  (-2 : ℝ) * (3 : ℝ) ≤ (-6 : ℝ)

private theorem check75 : claim75 := by
  unfold claim75
  norm_num

def claim76 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (1 : ℝ) * z0 ≤ (2 : ℝ) →
  (-1 : ℝ) * z0 + (1/2 : ℝ) * z3 ≤ (0 : ℝ) →
  (2 : ℝ) * z2 + (-3/2 : ℝ) * z3 ≤ (0 : ℝ) →
  (2 : ℝ) * z2 ≤ (6 : ℝ)

private theorem check76 : claim76 := by
  unfold claim76
  intro z0 z1 z2 z3 h0 h1 h2
  linear_combination (3 : ℝ) * h0 + (3 : ℝ) * h1 + (1 : ℝ) * h2

def claim77 : Prop :=
  (-1 : ℝ) * (3 : ℝ) + (-1 : ℝ) * (3 : ℝ) ≤ (0 : ℝ)

private theorem check77 : claim77 := by
  unfold claim77
  norm_num

def claim78 : Prop :=
  (-1 : ℝ) * (3 : ℝ) + (1 : ℝ) * (3 : ℝ) ≤ (0 : ℝ)

private theorem check78 : claim78 := by
  unfold claim78
  norm_num

def claim79 : Prop :=
  |(1 : ℝ)| ≤ 1

private theorem check79 : claim79 := by
  unfold claim79
  norm_num

def claim80 : Prop :=
  (3 : ℝ) = (1 : ℝ) * ((1 : ℝ) * (3 : ℝ))

private theorem check80 : claim80 := by
  unfold claim80
  norm_num

def claim81 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, (-1 : ℝ) * z0 ≤ (-2 : ℝ) →
  (1 : ℝ) * z0 + (-1/2 : ℝ) * z3 ≤ (0 : ℝ) →
  (-2 : ℝ) * z2 + (3/2 : ℝ) * z3 ≤ (0 : ℝ) →
  (-1 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (1 : ℝ) * z1 ≤ (0 : ℝ) →
  (0 : ℝ) ≤ (-6/11 : ℝ)

private theorem check81 : claim81 := by
  unfold claim81
  intro z0 z1 z2 z3 z4 h0 h1 h2 h3 h4
  linear_combination (3/11 : ℝ) * h0 + (3/11 : ℝ) * h1 + (1/11 : ℝ) * h2 + (2/11 : ℝ) * h3 + (2/11 : ℝ) * h4

def claim82 : Prop :=
  (-1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check82 : claim82 := by
  unfold claim82
  norm_num

def claim83 : Prop :=
  (-1 : ℝ) * (1 : ℝ) + (-1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check83 : claim83 := by
  unfold claim83
  norm_num

def claim84 : Prop :=
  (-1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check84 : claim84 := by
  unfold claim84
  norm_num

def claim85 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, (-1 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (1 : ℝ) * z1 ≤ (1 : ℝ) →
  (1 : ℝ) * z2 ≤ (1 : ℝ)

private theorem check85 : claim85 := by
  unfold claim85
  intro z0 z1 z2 z3 z4 h0 h1
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h1

def claim86 : Prop :=
  (1 : ℝ) * (3 : ℝ) ≤ (3 : ℝ)

private theorem check86 : claim86 := by
  unfold claim86
  norm_num

def claim87 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-1 : ℝ) * z0 ≤ (-2 : ℝ) →
  (1 : ℝ) * z0 + (-1/2 : ℝ) * z3 ≤ (0 : ℝ) →
  (-2 : ℝ) * z2 + (3/2 : ℝ) * z3 ≤ (0 : ℝ) →
  (-1 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z1 ≤ (-3 : ℝ)

private theorem check87 : claim87 := by
  unfold claim87
  intro z0 z1 z2 z3 h0 h1 h2 h3
  linear_combination (3/2 : ℝ) * h0 + (3/2 : ℝ) * h1 + (1/2 : ℝ) * h2 + (1 : ℝ) * h3

theorem constraints : ((((((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) ∧ ((claim5 ∧ (claim6 ∧ claim7)) ∧ (claim8 ∧ (claim9 ∧ claim10)))) ∧ (((claim11 ∧ claim12) ∧ (claim13 ∧ (claim14 ∧ claim15))) ∧ ((claim16 ∧ (claim17 ∧ claim18)) ∧ (claim19 ∧ (claim20 ∧ claim21))))) ∧ ((((claim22 ∧ claim23) ∧ (claim24 ∧ (claim25 ∧ claim26))) ∧ ((claim27 ∧ (claim28 ∧ claim29)) ∧ (claim30 ∧ (claim31 ∧ claim32)))) ∧ (((claim33 ∧ claim34) ∧ (claim35 ∧ (claim36 ∧ claim37))) ∧ ((claim38 ∧ (claim39 ∧ claim40)) ∧ (claim41 ∧ (claim42 ∧ claim43)))))) ∧ (((((claim44 ∧ claim45) ∧ (claim46 ∧ (claim47 ∧ claim48))) ∧ ((claim49 ∧ (claim50 ∧ claim51)) ∧ (claim52 ∧ (claim53 ∧ claim54)))) ∧ (((claim55 ∧ claim56) ∧ (claim57 ∧ (claim58 ∧ claim59))) ∧ ((claim60 ∧ (claim61 ∧ claim62)) ∧ (claim63 ∧ (claim64 ∧ claim65))))) ∧ ((((claim66 ∧ claim67) ∧ (claim68 ∧ (claim69 ∧ claim70))) ∧ ((claim71 ∧ (claim72 ∧ claim73)) ∧ (claim74 ∧ (claim75 ∧ claim76)))) ∧ (((claim77 ∧ claim78) ∧ (claim79 ∧ (claim80 ∧ claim81))) ∧ ((claim82 ∧ (claim83 ∧ claim84)) ∧ (claim85 ∧ (claim86 ∧ claim87))))))) :=
  ⟨⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩, ⟨⟨check5, ⟨check6, check7⟩⟩, ⟨check8, ⟨check9, check10⟩⟩⟩⟩, ⟨⟨⟨check11, check12⟩, ⟨check13, ⟨check14, check15⟩⟩⟩, ⟨⟨check16, ⟨check17, check18⟩⟩, ⟨check19, ⟨check20, check21⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check22, check23⟩, ⟨check24, ⟨check25, check26⟩⟩⟩, ⟨⟨check27, ⟨check28, check29⟩⟩, ⟨check30, ⟨check31, check32⟩⟩⟩⟩, ⟨⟨⟨check33, check34⟩, ⟨check35, ⟨check36, check37⟩⟩⟩, ⟨⟨check38, ⟨check39, check40⟩⟩, ⟨check41, ⟨check42, check43⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check44, check45⟩, ⟨check46, ⟨check47, check48⟩⟩⟩, ⟨⟨check49, ⟨check50, check51⟩⟩, ⟨check52, ⟨check53, check54⟩⟩⟩⟩, ⟨⟨⟨check55, check56⟩, ⟨check57, ⟨check58, check59⟩⟩⟩, ⟨⟨check60, ⟨check61, check62⟩⟩, ⟨check63, ⟨check64, check65⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check66, check67⟩, ⟨check68, ⟨check69, check70⟩⟩⟩, ⟨⟨check71, ⟨check72, check73⟩⟩, ⟨check74, ⟨check75, check76⟩⟩⟩⟩, ⟨⟨⟨check77, check78⟩, ⟨check79, ⟨check80, check81⟩⟩⟩, ⟨⟨check82, ⟨check83, check84⟩⟩, ⟨check85, ⟨check86, check87⟩⟩⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms OrbitLaw.realize
#print axioms OrbitLaw.ray
#print axioms OrbitLaw.contrast
#print axioms OrbitLaw.rescale
#print axioms OrbitLaw.transfer
#print axioms OrbitLaw.material
#print axioms OrbitLaw.fractional
#print axioms OrbitLaw.span
#print axioms Calibrate.product
#print axioms Calibrate.lower
#print axioms Campaign.error
#print axioms OrbitLaw.recover
#print axioms OrbitLaw.normalize
#print axioms OrbitLaw.ratioSegment
#print axioms OrbitLaw.release
