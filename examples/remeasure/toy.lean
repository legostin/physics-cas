-- Polynomial identities, observation bounds and common-source reconstructions.
-- Differentiation, kernel completeness, compilation and plan enumeration are external.
import PhysicsCAS.Orbit

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ x0 x1 x2 : ℝ, (((-1 : ℝ) * x2) * ((-1 : ℝ) * x0)) - (x2 * x0) = (0 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro x0 x1 x2
  ring

def claim1 : Prop :=
  ∀ x0 x1 x2 : ℝ, (((-1 : ℝ) * x0) * (((-1 : ℝ) * x2) + ((-1 : ℝ) * x0))) - (x0 * (x2 + x0)) = (0 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro x0 x1 x2
  ring

def claim2 : Prop :=
  ∀ x0 x1 x2 : ℝ, (((-1 : ℝ) * x0) * (((-1 : ℝ) * x2) + ((-1 : ℝ) * x1))) - (x0 * (x2 + x1)) = (0 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro x0 x1 x2
  ring

def claim3 : Prop :=
  ∀ x0 x1 x2 : ℝ, (((-1 : ℝ) * x2) * ((-1 : ℝ) * x1)) - (x2 * x1) = (0 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro x0 x1 x2
  ring

def claim4 : Prop :=
  (-1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  (1 : ℝ) * (19/10 : ℝ) ≤ (21/10 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  (-1 : ℝ) * (19/10 : ℝ) ≤ (-19/10 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (-1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (1 : ℝ) * z3 ≤ (1 : ℝ) →
  (1 : ℝ) * z3 ≤ (1 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  intro z0 z1 z2 z3 h0
  linear_combination (1 : ℝ) * h0

def claim11 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z0 ≤ (-19/10 : ℝ) →
  (-1 : ℝ) * z0 ≤ (-19/10 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  intro z0 z1 z2 h0
  linear_combination (1 : ℝ) * h0

def claim12 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1 : ℝ) * z0 ≤ (21/10 : ℝ) →
  (1 : ℝ) * z0 ≤ (21/10 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  intro z0 z1 z2 h0
  linear_combination (1 : ℝ) * h0

def claim13 : Prop :=
  (29/21 : ℝ) ≤ ((29/10 : ℝ) / (19/10 : ℝ)) ∧ ((29/10 : ℝ) / (19/10 : ℝ)) ≤ (31/19 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  (29/21 : ℝ) ≤ ((31/10 : ℝ) / (19/10 : ℝ)) ∧ ((31/10 : ℝ) / (19/10 : ℝ)) ≤ (31/19 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  (29/21 : ℝ) ≤ ((29/10 : ℝ) / (21/10 : ℝ)) ∧ ((29/10 : ℝ) / (21/10 : ℝ)) ≤ (31/19 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  (29/21 : ℝ) ≤ ((31/10 : ℝ) / (21/10 : ℝ)) ∧ ((31/10 : ℝ) / (21/10 : ℝ)) ≤ (31/19 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  (7/3 : ℝ) ≤ ((49/10 : ℝ) / (19/10 : ℝ)) ∧ ((49/10 : ℝ) / (19/10 : ℝ)) ≤ (51/19 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  (7/3 : ℝ) ≤ ((51/10 : ℝ) / (19/10 : ℝ)) ∧ ((51/10 : ℝ) / (19/10 : ℝ)) ≤ (51/19 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  (7/3 : ℝ) ≤ ((49/10 : ℝ) / (21/10 : ℝ)) ∧ ((49/10 : ℝ) / (21/10 : ℝ)) ≤ (51/19 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  (7/3 : ℝ) ≤ ((51/10 : ℝ) / (21/10 : ℝ)) ∧ ((51/10 : ℝ) / (21/10 : ℝ)) ≤ (51/19 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  (-1 : ℝ) * (361/120 : ℝ) ≤ (0 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  (-1 : ℝ) * (19/10 : ℝ) + (8/21 : ℝ) * (361/120 : ℝ) ≤ (0 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  (1 : ℝ) * (19/10 : ℝ) + (-12/19 : ℝ) * (361/120 : ℝ) ≤ (0 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  (-1 : ℝ) * (361/90 : ℝ) + (4/3 : ℝ) * (361/120 : ℝ) ≤ (0 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  (1 : ℝ) * (361/90 : ℝ) + (-32/19 : ℝ) * (361/120 : ℝ) ≤ (0 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  (-1 : ℝ) * (361/120 : ℝ) + (1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

def claim27 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z0 ≤ (-19/10 : ℝ) →
  (1 : ℝ) * z0 + (-12/19 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (-1 : ℝ) * z2 ≤ (-589/120 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  intro z0 z1 z2 h0 h1
  linear_combination (31/12 : ℝ) * h0 + (19/12 : ℝ) * h1

def claim28 : Prop :=
  (-589/120 : ℝ) ≤ (-4908333333333333333333333333333/1000000000000000000000000000000 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1 : ℝ) * z0 ≤ (21/10 : ℝ) →
  (-1 : ℝ) * z0 + (8/21 : ℝ) * z2 ≤ (0 : ℝ) →
  (1 : ℝ) * z0 + (1 : ℝ) * z2 ≤ (609/80 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  intro z0 z1 z2 h0 h1
  linear_combination (29/8 : ℝ) * h0 + (21/8 : ℝ) * h1

def claim30 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z0 ≤ (-19/10 : ℝ) →
  (1 : ℝ) * z0 + (-12/19 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z1 + (4/3 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (-2527/360 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  intro z0 z1 z2 h0 h1 h2
  linear_combination (133/36 : ℝ) * h0 + (133/36 : ℝ) * h1 + (1 : ℝ) * h2

def claim31 : Prop :=
  (-2527/360 : ℝ) ≤ (-1754861111111111111111111111111/250000000000000000000000000000 : ℝ)

private theorem check31 : claim31 := by
  unfold claim31
  norm_num

def claim32 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1 : ℝ) * z0 ≤ (21/10 : ℝ) →
  (-1 : ℝ) * z0 + (8/21 : ℝ) * z2 ≤ (0 : ℝ) →
  (1 : ℝ) * z1 + (-32/19 : ℝ) * z2 ≤ (0 : ℝ) →
  (1 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (22491/1520 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  intro z0 z1 z2 h0 h1 h2
  linear_combination (1071/152 : ℝ) * h0 + (1071/152 : ℝ) * h1 + (1 : ℝ) * h2

def claim33 : Prop :=
  (22491/1520 : ℝ) ≤ (3699177631578947368421052631579/250000000000000000000000000000 : ℝ)

private theorem check33 : claim33 := by
  unfold claim33
  norm_num

def claim34 : Prop :=
  (-1 : ℝ) * (573337754629629629629629629629713172453703703703703703703703703/182640131578947368421052631578970750000000000000000000000000000 : ℝ) ≤ (0 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  norm_num

def claim35 : Prop :=
  (1 : ℝ) * (2809823333333333333333333333333709/1461121052631578947368421052631766 : ℝ) ≤ (21/10 : ℝ)

private theorem check35 : claim35 := by
  unfold claim35
  norm_num

def claim36 : Prop :=
  (-1 : ℝ) * (2809823333333333333333333333333709/1461121052631578947368421052631766 : ℝ) ≤ (-19/10 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  norm_num

def claim37 : Prop :=
  (-1 : ℝ) * (2809823333333333333333333333333709/1461121052631578947368421052631766 : ℝ) + (8/21 : ℝ) * (573337754629629629629629629629713172453703703703703703703703703/182640131578947368421052631578970750000000000000000000000000000 : ℝ) ≤ (0 : ℝ)

private theorem check37 : claim37 := by
  unfold claim37
  norm_num

def claim38 : Prop :=
  (1 : ℝ) * (2809823333333333333333333333333709/1461121052631578947368421052631766 : ℝ) + (-12/19 : ℝ) * (573337754629629629629629629629713172453703703703703703703703703/182640131578947368421052631578970750000000000000000000000000000 : ℝ) ≤ (0 : ℝ)

private theorem check38 : claim38 := by
  unfold claim38
  norm_num

def claim39 : Prop :=
  (-1 : ℝ) * (436235381944444444444444444444500301498538011695906432748538011/91320065789473684210526315789485375000000000000000000000000000 : ℝ) + (4/3 : ℝ) * (573337754629629629629629629629713172453703703703703703703703703/182640131578947368421052631578970750000000000000000000000000000 : ℝ) ≤ (0 : ℝ)

private theorem check39 : claim39 := by
  unfold claim39
  norm_num

def claim40 : Prop :=
  (1 : ℝ) * (436235381944444444444444444444500301498538011695906432748538011/91320065789473684210526315789485375000000000000000000000000000 : ℝ) + (-32/19 : ℝ) * (573337754629629629629629629629713172453703703703703703703703703/182640131578947368421052631578970750000000000000000000000000000 : ℝ) ≤ (0 : ℝ)

private theorem check40 : claim40 := by
  unfold claim40
  norm_num

def claim41 : Prop :=
  (6808333333333333333333333333333/1000000000000000000000000000000 : ℝ) * (2809823333333333333333333333333709/1461121052631578947368421052631766 : ℝ) + (-6/5 : ℝ) * (573337754629629629629629629629713172453703703703703703703703703/182640131578947368421052631578970750000000000000000000000000000 : ℝ) ≤ (93258333333333333333333333333327/10000000000000000000000000000000 : ℝ)

private theorem check41 : claim41 := by
  unfold claim41
  norm_num

def claim42 : Prop :=
  (-761/80 : ℝ) * (2809823333333333333333333333333709/1461121052631578947368421052631766 : ℝ) + (1 : ℝ) * (573337754629629629629629629629713172453703703703703703703703703/182640131578947368421052631578970750000000000000000000000000000 : ℝ) ≤ (-11571/800 : ℝ)

private theorem check42 : claim42 := by
  unfold claim42
  norm_num

def claim43 : Prop :=
  (-7008333333333333333333333333333/1000000000000000000000000000000 : ℝ) * (2809823333333333333333333333333709/1461121052631578947368421052631766 : ℝ) + (4/5 : ℝ) * (573337754629629629629629629629713172453703703703703703703703703/182640131578947368421052631578970750000000000000000000000000000 : ℝ) ≤ (-103074999999999999999999999999993/10000000000000000000000000000000 : ℝ)

private theorem check43 : claim43 := by
  unfold claim43
  norm_num

def claim44 : Prop :=
  (777/80 : ℝ) * (2809823333333333333333333333333709/1461121052631578947368421052631766 : ℝ) + (-1 : ℝ) * (573337754629629629629629629629713172453703703703703703703703703/182640131578947368421052631578970750000000000000000000000000000 : ℝ) ≤ (12789/800 : ℝ)

private theorem check44 : claim44 := by
  unfold claim44
  norm_num

def claim45 : Prop :=
  (1754861111111111111111111111111/250000000000000000000000000000 : ℝ) * (2809823333333333333333333333333709/1461121052631578947368421052631766 : ℝ) + (19/10 : ℝ) * (436235381944444444444444444444500301498538011695906432748538011/91320065789473684210526315789485375000000000000000000000000000 : ℝ) + (-16/5 : ℝ) * (573337754629629629629629629629713172453703703703703703703703703/182640131578947368421052631578970750000000000000000000000000000 : ℝ) ≤ (33342361111111111111111111111109/2500000000000000000000000000000 : ℝ)

private theorem check45 : claim45 := by
  unfold claim45
  norm_num

def claim46 : Prop :=
  (-3699177631578947368421052631579/250000000000000000000000000000 : ℝ) * (2809823333333333333333333333333709/1461121052631578947368421052631766 : ℝ) + (-19/10 : ℝ) * (436235381944444444444444444444500301498538011695906432748538011/91320065789473684210526315789485375000000000000000000000000000 : ℝ) + (3 : ℝ) * (573337754629629629629629629629713172453703703703703703703703703/182640131578947368421052631578970750000000000000000000000000000 : ℝ) ≤ (-70284375000000000000000000000001/2500000000000000000000000000000 : ℝ)

private theorem check46 : claim46 := by
  unfold claim46
  norm_num

def claim47 : Prop :=
  (-1754861111111111111111111111111/250000000000000000000000000000 : ℝ) * (2809823333333333333333333333333709/1461121052631578947368421052631766 : ℝ) + (-21/10 : ℝ) * (436235381944444444444444444444500301498538011695906432748538011/91320065789473684210526315789485375000000000000000000000000000 : ℝ) + (14/5 : ℝ) * (573337754629629629629629629629713172453703703703703703703703703/182640131578947368421052631578970750000000000000000000000000000 : ℝ) ≤ (-36852083333333333333333333333331/2500000000000000000000000000000 : ℝ)

private theorem check47 : claim47 := by
  unfold claim47
  norm_num

def claim48 : Prop :=
  (3699177631578947368421052631579/250000000000000000000000000000 : ℝ) * (2809823333333333333333333333333709/1461121052631578947368421052631766 : ℝ) + (21/10 : ℝ) * (436235381944444444444444444444500301498538011695906432748538011/91320065789473684210526315789485375000000000000000000000000000 : ℝ) + (-3 : ℝ) * (573337754629629629629629629629713172453703703703703703703703703/182640131578947368421052631578970750000000000000000000000000000 : ℝ) ≤ (77682730263157894736842105263159/2500000000000000000000000000000 : ℝ)

private theorem check48 : claim48 := by
  unfold claim48
  norm_num

def claim49 : Prop :=
  (-1 : ℝ) * (573337754629629629629629629629713172453703703703703703703703703/182640131578947368421052631578970750000000000000000000000000000 : ℝ) + (1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check49 : claim49 := by
  unfold claim49
  norm_num

def claim50 : Prop :=
  (-1 : ℝ) * (19/4 : ℝ) + (4/3 : ℝ) * (361/120 : ℝ) ≤ (0 : ℝ)

private theorem check50 : claim50 := by
  unfold claim50
  norm_num

def claim51 : Prop :=
  (1 : ℝ) * (19/4 : ℝ) + (-32/19 : ℝ) * (361/120 : ℝ) ≤ (0 : ℝ)

private theorem check51 : claim51 := by
  unfold claim51
  norm_num

def claim52 : Prop :=
  (6808333333333333333333333333333/1000000000000000000000000000000 : ℝ) * (19/10 : ℝ) + (-6/5 : ℝ) * (361/120 : ℝ) ≤ (93258333333333333333333333333327/10000000000000000000000000000000 : ℝ)

private theorem check52 : claim52 := by
  unfold claim52
  norm_num

def claim53 : Prop :=
  (-761/80 : ℝ) * (19/10 : ℝ) + (1 : ℝ) * (361/120 : ℝ) ≤ (-11571/800 : ℝ)

private theorem check53 : claim53 := by
  unfold claim53
  norm_num

def claim54 : Prop :=
  (-7008333333333333333333333333333/1000000000000000000000000000000 : ℝ) * (19/10 : ℝ) + (4/5 : ℝ) * (361/120 : ℝ) ≤ (-103074999999999999999999999999993/10000000000000000000000000000000 : ℝ)

private theorem check54 : claim54 := by
  unfold claim54
  norm_num

def claim55 : Prop :=
  (777/80 : ℝ) * (19/10 : ℝ) + (-1 : ℝ) * (361/120 : ℝ) ≤ (12789/800 : ℝ)

private theorem check55 : claim55 := by
  unfold claim55
  norm_num

def claim56 : Prop :=
  (1754861111111111111111111111111/250000000000000000000000000000 : ℝ) * (19/10 : ℝ) + (19/10 : ℝ) * (19/4 : ℝ) + (-16/5 : ℝ) * (361/120 : ℝ) ≤ (33342361111111111111111111111109/2500000000000000000000000000000 : ℝ)

private theorem check56 : claim56 := by
  unfold claim56
  norm_num

def claim57 : Prop :=
  (-3699177631578947368421052631579/250000000000000000000000000000 : ℝ) * (19/10 : ℝ) + (-19/10 : ℝ) * (19/4 : ℝ) + (3 : ℝ) * (361/120 : ℝ) ≤ (-70284375000000000000000000000001/2500000000000000000000000000000 : ℝ)

private theorem check57 : claim57 := by
  unfold claim57
  norm_num

def claim58 : Prop :=
  (-1754861111111111111111111111111/250000000000000000000000000000 : ℝ) * (19/10 : ℝ) + (-21/10 : ℝ) * (19/4 : ℝ) + (14/5 : ℝ) * (361/120 : ℝ) ≤ (-36852083333333333333333333333331/2500000000000000000000000000000 : ℝ)

private theorem check58 : claim58 := by
  unfold claim58
  norm_num

def claim59 : Prop :=
  (3699177631578947368421052631579/250000000000000000000000000000 : ℝ) * (19/10 : ℝ) + (21/10 : ℝ) * (19/4 : ℝ) + (-3 : ℝ) * (361/120 : ℝ) ≤ (77682730263157894736842105263159/2500000000000000000000000000000 : ℝ)

private theorem check59 : claim59 := by
  unfold claim59
  norm_num

def claim60 : Prop :=
  (1 : ℝ) * (19/4 : ℝ) ≤ (19/4 : ℝ)

private theorem check60 : claim60 := by
  unfold claim60
  norm_num

def claim61 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z0 ≤ (-19/10 : ℝ) →
  (6808333333333333333333333333333/1000000000000000000000000000000 : ℝ) * z0 + (-6/5 : ℝ) * z2 ≤ (93258333333333333333333333333327/10000000000000000000000000000000 : ℝ) →
  (-3699177631578947368421052631579/250000000000000000000000000000 : ℝ) * z0 + (-19/10 : ℝ) * z1 + (3 : ℝ) * z2 ≤ (-70284375000000000000000000000001/2500000000000000000000000000000 : ℝ) →
  (-1 : ℝ) * z1 ≤ (-19/4 : ℝ)

private theorem check61 : claim61 := by
  unfold claim61
  intro z0 z1 z2 h0 h1 h2
  linear_combination (4448245614035087719298245614033/3800000000000000000000000000000 : ℝ) * h0 + (25/19 : ℝ) * h1 + (10/19 : ℝ) * h2

def claim62 : Prop :=
  (-1 : ℝ) * (441/80 : ℝ) ≤ (0 : ℝ)

private theorem check62 : claim62 := by
  unfold claim62
  norm_num

def claim63 : Prop :=
  (1 : ℝ) * (21/10 : ℝ) ≤ (21/10 : ℝ)

private theorem check63 : claim63 := by
  unfold claim63
  norm_num

def claim64 : Prop :=
  (-1 : ℝ) * (21/10 : ℝ) ≤ (-19/10 : ℝ)

private theorem check64 : claim64 := by
  unfold claim64
  norm_num

def claim65 : Prop :=
  (-1 : ℝ) * (21/10 : ℝ) + (8/21 : ℝ) * (441/80 : ℝ) ≤ (0 : ℝ)

private theorem check65 : claim65 := by
  unfold claim65
  norm_num

def claim66 : Prop :=
  (1 : ℝ) * (21/10 : ℝ) + (-12/19 : ℝ) * (441/80 : ℝ) ≤ (0 : ℝ)

private theorem check66 : claim66 := by
  unfold claim66
  norm_num

def claim67 : Prop :=
  (-1 : ℝ) * (63/8 : ℝ) + (4/3 : ℝ) * (441/80 : ℝ) ≤ (0 : ℝ)

private theorem check67 : claim67 := by
  unfold claim67
  norm_num

def claim68 : Prop :=
  (1 : ℝ) * (63/8 : ℝ) + (-32/19 : ℝ) * (441/80 : ℝ) ≤ (0 : ℝ)

private theorem check68 : claim68 := by
  unfold claim68
  norm_num

def claim69 : Prop :=
  (6808333333333333333333333333333/1000000000000000000000000000000 : ℝ) * (21/10 : ℝ) + (-6/5 : ℝ) * (441/80 : ℝ) ≤ (93258333333333333333333333333327/10000000000000000000000000000000 : ℝ)

private theorem check69 : claim69 := by
  unfold claim69
  norm_num

def claim70 : Prop :=
  (-761/80 : ℝ) * (21/10 : ℝ) + (1 : ℝ) * (441/80 : ℝ) ≤ (-11571/800 : ℝ)

private theorem check70 : claim70 := by
  unfold claim70
  norm_num

def claim71 : Prop :=
  (-7008333333333333333333333333333/1000000000000000000000000000000 : ℝ) * (21/10 : ℝ) + (4/5 : ℝ) * (441/80 : ℝ) ≤ (-103074999999999999999999999999993/10000000000000000000000000000000 : ℝ)

private theorem check71 : claim71 := by
  unfold claim71
  norm_num

def claim72 : Prop :=
  (777/80 : ℝ) * (21/10 : ℝ) + (-1 : ℝ) * (441/80 : ℝ) ≤ (12789/800 : ℝ)

private theorem check72 : claim72 := by
  unfold claim72
  norm_num

def claim73 : Prop :=
  (1754861111111111111111111111111/250000000000000000000000000000 : ℝ) * (21/10 : ℝ) + (19/10 : ℝ) * (63/8 : ℝ) + (-16/5 : ℝ) * (441/80 : ℝ) ≤ (33342361111111111111111111111109/2500000000000000000000000000000 : ℝ)

private theorem check73 : claim73 := by
  unfold claim73
  norm_num

def claim74 : Prop :=
  (-3699177631578947368421052631579/250000000000000000000000000000 : ℝ) * (21/10 : ℝ) + (-19/10 : ℝ) * (63/8 : ℝ) + (3 : ℝ) * (441/80 : ℝ) ≤ (-70284375000000000000000000000001/2500000000000000000000000000000 : ℝ)

private theorem check74 : claim74 := by
  unfold claim74
  norm_num

def claim75 : Prop :=
  (-1754861111111111111111111111111/250000000000000000000000000000 : ℝ) * (21/10 : ℝ) + (-21/10 : ℝ) * (63/8 : ℝ) + (14/5 : ℝ) * (441/80 : ℝ) ≤ (-36852083333333333333333333333331/2500000000000000000000000000000 : ℝ)

private theorem check75 : claim75 := by
  unfold claim75
  norm_num

def claim76 : Prop :=
  (3699177631578947368421052631579/250000000000000000000000000000 : ℝ) * (21/10 : ℝ) + (21/10 : ℝ) * (63/8 : ℝ) + (-3 : ℝ) * (441/80 : ℝ) ≤ (77682730263157894736842105263159/2500000000000000000000000000000 : ℝ)

private theorem check76 : claim76 := by
  unfold claim76
  norm_num

def claim77 : Prop :=
  (-1 : ℝ) * (63/8 : ℝ) ≤ (-63/8 : ℝ)

private theorem check77 : claim77 := by
  unfold claim77
  norm_num

def claim78 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1 : ℝ) * z0 ≤ (21/10 : ℝ) →
  (-761/80 : ℝ) * z0 + (1 : ℝ) * z2 ≤ (-11571/800 : ℝ) →
  (3699177631578947368421052631579/250000000000000000000000000000 : ℝ) * z0 + (21/10 : ℝ) * z1 + (-3 : ℝ) * z2 ≤ (77682730263157894736842105263159/2500000000000000000000000000000 : ℝ) →
  (1 : ℝ) * z1 ≤ (63/8 : ℝ)

private theorem check78 : claim78 := by
  unfold claim78
  intro z0 z1 z2 h0 h1 h2
  linear_combination (490742481203007518796992481203/75000000000000000000000000000 : ℝ) * h0 + (10/7 : ℝ) * h1 + (10/21 : ℝ) * h2

def claim79 : Prop :=
  0 < (4 : ℝ)

private theorem check79 : claim79 := by
  unfold claim79
  norm_num

def claim80 : Prop :=
  (4 : ℝ) + ((0 : ℝ)) = (4 : ℝ) * (1 : ℝ)

private theorem check80 : claim80 := by
  unfold claim80
  norm_num

def claim81 : Prop :=
  (4 : ℝ) + ((1 : ℝ) * (2 : ℝ)) = (4 : ℝ) * (3/2 : ℝ)

private theorem check81 : claim81 := by
  unfold claim81
  norm_num

def claim82 : Prop :=
  (4 : ℝ) + ((1 : ℝ) * (6 : ℝ)) = (4 : ℝ) * (5/2 : ℝ)

private theorem check82 : claim82 := by
  unfold claim82
  norm_num

def claim83 : Prop :=
  (19/10 : ℝ) * (4 : ℝ) ≤ (2 : ℝ) * (4 : ℝ) ∧ (2 : ℝ) * (4 : ℝ) ≤ (21/10 : ℝ) * (4 : ℝ)

private theorem check83 : claim83 := by
  unfold claim83
  norm_num

def claim84 : Prop :=
  (29/10 : ℝ) * (4 : ℝ) ≤ (2 : ℝ) * (6 : ℝ) ∧ (2 : ℝ) * (6 : ℝ) ≤ (31/10 : ℝ) * (4 : ℝ)

private theorem check84 : claim84 := by
  unfold claim84
  norm_num

def claim85 : Prop :=
  (49/10 : ℝ) * (4 : ℝ) ≤ (2 : ℝ) * (10 : ℝ) ∧ (2 : ℝ) * (10 : ℝ) ≤ (51/10 : ℝ) * (4 : ℝ)

private theorem check85 : claim85 := by
  unfold claim85
  norm_num

def claim86 : Prop :=
  0 < (409/96 : ℝ)

private theorem check86 : claim86 := by
  unfold claim86
  norm_num

def claim87 : Prop :=
  (409/96 : ℝ) + ((0 : ℝ)) = (409/96 : ℝ) * (1 : ℝ)

private theorem check87 : claim87 := by
  unfold claim87
  norm_num

def claim88 : Prop :=
  (409/96 : ℝ) + ((1 : ℝ) * (2 : ℝ)) = (409/96 : ℝ) * (601/409 : ℝ)

private theorem check88 : claim88 := by
  unfold claim88
  norm_num

def claim89 : Prop :=
  (409/96 : ℝ) + ((1 : ℝ) * (101/16 : ℝ)) = (409/96 : ℝ) * (1015/409 : ℝ)

private theorem check89 : claim89 := by
  unfold claim89
  norm_num

def claim90 : Prop :=
  (19/10 : ℝ) * (409/96 : ℝ) ≤ (2 : ℝ) * (409/96 : ℝ) ∧ (2 : ℝ) * (409/96 : ℝ) ≤ (21/10 : ℝ) * (409/96 : ℝ)

private theorem check90 : claim90 := by
  unfold claim90
  norm_num

def claim91 : Prop :=
  (29/10 : ℝ) * (409/96 : ℝ) ≤ (2 : ℝ) * (601/96 : ℝ) ∧ (2 : ℝ) * (601/96 : ℝ) ≤ (31/10 : ℝ) * (409/96 : ℝ)

private theorem check91 : claim91 := by
  unfold claim91
  norm_num

def claim92 : Prop :=
  (49/10 : ℝ) * (409/96 : ℝ) ≤ (2 : ℝ) * (1015/96 : ℝ) ∧ (2 : ℝ) * (1015/96 : ℝ) ≤ (51/10 : ℝ) * (409/96 : ℝ)

private theorem check92 : claim92 := by
  unfold claim92
  norm_num

def claim93 : Prop :=
  0 < (361/120 : ℝ)

private theorem check93 : claim93 := by
  unfold claim93
  norm_num

def claim94 : Prop :=
  (361/120 : ℝ) + ((0 : ℝ)) = (361/120 : ℝ) * (1 : ℝ)

private theorem check94 : claim94 := by
  unfold claim94
  norm_num

def claim95 : Prop :=
  (361/120 : ℝ) + ((1 : ℝ) * (19/10 : ℝ)) = (361/120 : ℝ) * (31/19 : ℝ)

private theorem check95 : claim95 := by
  unfold claim95
  norm_num

def claim96 : Prop :=
  (361/120 : ℝ) + ((1 : ℝ) * (19/4 : ℝ)) = (361/120 : ℝ) * (49/19 : ℝ)

private theorem check96 : claim96 := by
  unfold claim96
  norm_num

def claim97 : Prop :=
  (19/10 : ℝ) * (361/120 : ℝ) ≤ (19/10 : ℝ) * (361/120 : ℝ) ∧ (19/10 : ℝ) * (361/120 : ℝ) ≤ (21/10 : ℝ) * (361/120 : ℝ)

private theorem check97 : claim97 := by
  unfold claim97
  norm_num

def claim98 : Prop :=
  (29/10 : ℝ) * (361/120 : ℝ) ≤ (19/10 : ℝ) * (589/120 : ℝ) ∧ (19/10 : ℝ) * (589/120 : ℝ) ≤ (31/10 : ℝ) * (361/120 : ℝ)

private theorem check98 : claim98 := by
  unfold claim98
  norm_num

def claim99 : Prop :=
  (49/10 : ℝ) * (361/120 : ℝ) ≤ (19/10 : ℝ) * (931/120 : ℝ) ∧ (19/10 : ℝ) * (931/120 : ℝ) ≤ (51/10 : ℝ) * (361/120 : ℝ)

private theorem check99 : claim99 := by
  unfold claim99
  norm_num

def claim100 : Prop :=
  0 < (441/80 : ℝ)

private theorem check100 : claim100 := by
  unfold claim100
  norm_num

def claim101 : Prop :=
  (441/80 : ℝ) + ((0 : ℝ)) = (441/80 : ℝ) * (1 : ℝ)

private theorem check101 : claim101 := by
  unfold claim101
  norm_num

def claim102 : Prop :=
  (441/80 : ℝ) + ((1 : ℝ) * (21/10 : ℝ)) = (441/80 : ℝ) * (29/21 : ℝ)

private theorem check102 : claim102 := by
  unfold claim102
  norm_num

def claim103 : Prop :=
  (441/80 : ℝ) + ((1 : ℝ) * (63/8 : ℝ)) = (441/80 : ℝ) * (17/7 : ℝ)

private theorem check103 : claim103 := by
  unfold claim103
  norm_num

def claim104 : Prop :=
  (19/10 : ℝ) * (441/80 : ℝ) ≤ (21/10 : ℝ) * (441/80 : ℝ) ∧ (21/10 : ℝ) * (441/80 : ℝ) ≤ (21/10 : ℝ) * (441/80 : ℝ)

private theorem check104 : claim104 := by
  unfold claim104
  norm_num

def claim105 : Prop :=
  (29/10 : ℝ) * (441/80 : ℝ) ≤ (21/10 : ℝ) * (609/80 : ℝ) ∧ (21/10 : ℝ) * (609/80 : ℝ) ≤ (31/10 : ℝ) * (441/80 : ℝ)

private theorem check105 : claim105 := by
  unfold claim105
  norm_num

def claim106 : Prop :=
  (49/10 : ℝ) * (441/80 : ℝ) ≤ (21/10 : ℝ) * (1071/80 : ℝ) ∧ (21/10 : ℝ) * (1071/80 : ℝ) ≤ (51/10 : ℝ) * (441/80 : ℝ)

private theorem check106 : claim106 := by
  unfold claim106
  norm_num

def claim107 : Prop :=
  0 ≤ (2/5 : ℝ) ∧ 0 ≤ (793/1920 : ℝ) ∧ 0 ≤ (409/960 : ℝ)

private theorem check107 : claim107 := by
  unfold claim107
  norm_num

def claim108 : Prop :=
  0 ≤ (2/5 : ℝ) ∧ 0 ≤ (181/640 : ℝ) ∧ 0 ≤ (53/320 : ℝ)

private theorem check108 : claim108 := by
  unfold claim108
  norm_num

def claim109 : Prop :=
  0 ≤ (2/5 : ℝ) ∧ 0 ≤ (1043/1920 : ℝ) ∧ 0 ≤ (659/960 : ℝ)

private theorem check109 : claim109 := by
  unfold claim109
  norm_num

def claim110 : Prop :=
  0 ≤ (2/5 : ℝ) ∧ 0 ≤ (643/1920 : ℝ) ∧ 0 ≤ (259/960 : ℝ)

private theorem check110 : claim110 := by
  unfold claim110
  norm_num

def claim111 : Prop :=
  0 ≤ (2/5 : ℝ) ∧ 0 ≤ (943/1920 : ℝ) ∧ 0 ≤ (559/960 : ℝ)

private theorem check111 : claim111 := by
  unfold claim111
  norm_num

def claim112 : Prop :=
  0 ≤ (2/5 : ℝ) ∧ 0 ≤ (361/2400 : ℝ) ∧ 0 ≤ (0 : ℝ)

private theorem check112 : claim112 := by
  unfold claim112
  norm_num

def claim113 : Prop :=
  0 ≤ (2/5 : ℝ) ∧ 0 ≤ (1321/2400 : ℝ) ∧ 0 ≤ (361/600 : ℝ)

private theorem check113 : claim113 := by
  unfold claim113
  norm_num

def claim114 : Prop :=
  0 ≤ (2/5 : ℝ) ∧ 0 ≤ (357/800 : ℝ) ∧ 0 ≤ (361/600 : ℝ)

private theorem check114 : claim114 := by
  unfold claim114
  norm_num

def claim115 : Prop :=
  0 ≤ (2/5 : ℝ) ∧ 0 ≤ (611/2400 : ℝ) ∧ 0 ≤ (0 : ℝ)

private theorem check115 : claim115 := by
  unfold claim115
  norm_num

def claim116 : Prop :=
  0 ≤ (2/5 : ℝ) ∧ 0 ≤ (211/2400 : ℝ) ∧ 0 ≤ (0 : ℝ)

private theorem check116 : claim116 := by
  unfold claim116
  norm_num

def claim117 : Prop :=
  0 ≤ (2/5 : ℝ) ∧ 0 ≤ (1471/2400 : ℝ) ∧ 0 ≤ (361/600 : ℝ)

private theorem check117 : claim117 := by
  unfold claim117
  norm_num

def claim118 : Prop :=
  0 ≤ (2/5 : ℝ) ∧ 0 ≤ (1081/1600 : ℝ) ∧ 0 ≤ (441/400 : ℝ)

private theorem check118 : claim118 := by
  unfold claim118
  norm_num

def claim119 : Prop :=
  0 ≤ (2/5 : ℝ) ∧ 0 ≤ (441/1600 : ℝ) ∧ 0 ≤ (0 : ℝ)

private theorem check119 : claim119 := by
  unfold claim119
  norm_num

def claim120 : Prop :=
  0 ≤ (2/5 : ℝ) ∧ 0 ≤ (191/1600 : ℝ) ∧ 0 ≤ (0 : ℝ)

private theorem check120 : claim120 := by
  unfold claim120
  norm_num

def claim121 : Prop :=
  0 ≤ (2/5 : ℝ) ∧ 0 ≤ (1331/1600 : ℝ) ∧ 0 ≤ (441/400 : ℝ)

private theorem check121 : claim121 := by
  unfold claim121
  norm_num

def claim122 : Prop :=
  0 ≤ (2/5 : ℝ) ∧ 0 ≤ (931/1600 : ℝ) ∧ 0 ≤ (441/400 : ℝ)

private theorem check122 : claim122 := by
  unfold claim122
  norm_num

def claim123 : Prop :=
  0 ≤ (2/5 : ℝ) ∧ 0 ≤ (591/1600 : ℝ) ∧ 0 ≤ (0 : ℝ)

private theorem check123 : claim123 := by
  unfold claim123
  norm_num

def claim124 : Prop :=
  ∀ x0 x1 x2 : ℝ, (x0 ^ 2) * (x2 * x1) + (x0 * x1) * ((-1 : ℝ) * x2 * x0) = 0

private theorem check124 : claim124 := by
  unfold claim124
  intro x0 x1 x2
  ring

theorem constraints : ((((((claim0 ∧ (claim1 ∧ claim2)) ∧ ((claim3 ∧ claim4) ∧ (claim5 ∧ claim6))) ∧ (((claim7 ∧ claim8) ∧ (claim9 ∧ claim10)) ∧ ((claim11 ∧ claim12) ∧ (claim13 ∧ claim14)))) ∧ ((((claim15 ∧ claim16) ∧ (claim17 ∧ claim18)) ∧ ((claim19 ∧ claim20) ∧ (claim21 ∧ claim22))) ∧ (((claim23 ∧ claim24) ∧ (claim25 ∧ claim26)) ∧ ((claim27 ∧ claim28) ∧ (claim29 ∧ claim30))))) ∧ ((((claim31 ∧ (claim32 ∧ claim33)) ∧ ((claim34 ∧ claim35) ∧ (claim36 ∧ claim37))) ∧ (((claim38 ∧ claim39) ∧ (claim40 ∧ claim41)) ∧ ((claim42 ∧ claim43) ∧ (claim44 ∧ claim45)))) ∧ ((((claim46 ∧ claim47) ∧ (claim48 ∧ claim49)) ∧ ((claim50 ∧ claim51) ∧ (claim52 ∧ claim53))) ∧ (((claim54 ∧ claim55) ∧ (claim56 ∧ claim57)) ∧ ((claim58 ∧ claim59) ∧ (claim60 ∧ claim61)))))) ∧ (((((claim62 ∧ (claim63 ∧ claim64)) ∧ ((claim65 ∧ claim66) ∧ (claim67 ∧ claim68))) ∧ (((claim69 ∧ claim70) ∧ (claim71 ∧ claim72)) ∧ ((claim73 ∧ claim74) ∧ (claim75 ∧ claim76)))) ∧ ((((claim77 ∧ claim78) ∧ (claim79 ∧ claim80)) ∧ ((claim81 ∧ claim82) ∧ (claim83 ∧ claim84))) ∧ (((claim85 ∧ claim86) ∧ (claim87 ∧ claim88)) ∧ ((claim89 ∧ claim90) ∧ (claim91 ∧ claim92))))) ∧ (((((claim93 ∧ claim94) ∧ (claim95 ∧ claim96)) ∧ ((claim97 ∧ claim98) ∧ (claim99 ∧ claim100))) ∧ (((claim101 ∧ claim102) ∧ (claim103 ∧ claim104)) ∧ ((claim105 ∧ claim106) ∧ (claim107 ∧ claim108)))) ∧ ((((claim109 ∧ claim110) ∧ (claim111 ∧ claim112)) ∧ ((claim113 ∧ claim114) ∧ (claim115 ∧ claim116))) ∧ (((claim117 ∧ claim118) ∧ (claim119 ∧ claim120)) ∧ ((claim121 ∧ claim122) ∧ (claim123 ∧ claim124))))))) :=
  ⟨⟨⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨⟨check3, check4⟩, ⟨check5, check6⟩⟩⟩, ⟨⟨⟨check7, check8⟩, ⟨check9, check10⟩⟩, ⟨⟨check11, check12⟩, ⟨check13, check14⟩⟩⟩⟩, ⟨⟨⟨⟨check15, check16⟩, ⟨check17, check18⟩⟩, ⟨⟨check19, check20⟩, ⟨check21, check22⟩⟩⟩, ⟨⟨⟨check23, check24⟩, ⟨check25, check26⟩⟩, ⟨⟨check27, check28⟩, ⟨check29, check30⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check31, ⟨check32, check33⟩⟩, ⟨⟨check34, check35⟩, ⟨check36, check37⟩⟩⟩, ⟨⟨⟨check38, check39⟩, ⟨check40, check41⟩⟩, ⟨⟨check42, check43⟩, ⟨check44, check45⟩⟩⟩⟩, ⟨⟨⟨⟨check46, check47⟩, ⟨check48, check49⟩⟩, ⟨⟨check50, check51⟩, ⟨check52, check53⟩⟩⟩, ⟨⟨⟨check54, check55⟩, ⟨check56, check57⟩⟩, ⟨⟨check58, check59⟩, ⟨check60, check61⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check62, ⟨check63, check64⟩⟩, ⟨⟨check65, check66⟩, ⟨check67, check68⟩⟩⟩, ⟨⟨⟨check69, check70⟩, ⟨check71, check72⟩⟩, ⟨⟨check73, check74⟩, ⟨check75, check76⟩⟩⟩⟩, ⟨⟨⟨⟨check77, check78⟩, ⟨check79, check80⟩⟩, ⟨⟨check81, check82⟩, ⟨check83, check84⟩⟩⟩, ⟨⟨⟨check85, check86⟩, ⟨check87, check88⟩⟩, ⟨⟨check89, check90⟩, ⟨check91, check92⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check93, check94⟩, ⟨check95, check96⟩⟩, ⟨⟨check97, check98⟩, ⟨check99, check100⟩⟩⟩, ⟨⟨⟨check101, check102⟩, ⟨check103, check104⟩⟩, ⟨⟨check105, check106⟩, ⟨check107, check108⟩⟩⟩⟩, ⟨⟨⟨⟨check109, check110⟩, ⟨check111, check112⟩⟩, ⟨⟨check113, check114⟩, ⟨check115, check116⟩⟩⟩, ⟨⟨⟨check117, check118⟩, ⟨check119, check120⟩⟩, ⟨⟨check121, check122⟩, ⟨check123, check124⟩⟩⟩⟩⟩⟩⟩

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
#print axioms OrbitLaw.observed
#print axioms OrbitLaw.secant
#print axioms OrbitLaw.band
#print axioms OrbitLaw.rectangle
#print axioms OrbitLaw.segment
#print axioms OrbitLaw.proxy
#print axioms OrbitLaw.overlap
