-- Identities for arbitrary source strengths, ambiguity witnesses and compiled LP facts.
-- Matrix construction, generic ranks, plan search and projection assembly are external.
import PhysicsCAS.Coherence

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 g0 : ℝ, (1 : ℝ) * (g0 * ((0 : ℝ))) = 0

private theorem check0 : claim0 := by
  unfold claim0
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 g0
  ring

def claim1 : Prop :=
  ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 g0 : ℝ, (1 : ℝ) * (g0 * ((-1 : ℝ) * x0 + (1 : ℝ) * x2 + (-1 : ℝ) * x4 + (1 : ℝ) * x9)) + (-1 : ℝ) * (g0 * ((-1 : ℝ) * x0 + (1 : ℝ) * x2 + (-1 : ℝ) * x4 + (1 : ℝ) * x9)) = 0

private theorem check1 : claim1 := by
  unfold claim1
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 g0
  ring

def claim2 : Prop :=
  ((1 : ℝ) * ((0 : ℝ))) = ((1 : ℝ) * ((0 : ℝ)))

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) + (-1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ))) = ((1 : ℝ) * ((-1 : ℝ) * (7/4 : ℝ) + (1 : ℝ) * (3/2 : ℝ) + (-1 : ℝ) * (3/4 : ℝ) + (1 : ℝ) * (1 : ℝ)))

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) + (2 : ℝ) * (1 : ℝ) + (2 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ))) = ((1 : ℝ) * ((1 : ℝ) * (3/2 : ℝ) + (1 : ℝ) * (1 : ℝ) + (2 : ℝ) * (3/4 : ℝ) + (2 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ)))

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) + (3 : ℝ) * (1 : ℝ) + (2 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ))) = ((1 : ℝ) * ((1 : ℝ) * (7/4 : ℝ) + (1 : ℝ) * (1 : ℝ) + (3 : ℝ) * (3/4 : ℝ) + (2 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ)))

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) + (-3 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ))) = ((1 : ℝ) * ((-1 : ℝ) * (7/4 : ℝ) + (1 : ℝ) * (1 : ℝ) + (-3 : ℝ) * (3/4 : ℝ) + (1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ)))

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) + (-3 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ))) ≠ ((1 : ℝ) * ((-1 : ℝ) * (7/4 : ℝ) + (1 : ℝ) * (3/2 : ℝ) + (-3 : ℝ) * (3/4 : ℝ) + (1 : ℝ) * (3/4 : ℝ) + (1 : ℝ) * (1 : ℝ)))

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 g0 : ℝ, (1 : ℝ) * (g0 * ((1 : ℝ) * x2 + (1 : ℝ) * x3 + (2 : ℝ) * x6 + (2 : ℝ) * x7 + (1 : ℝ) * x9 + (1 : ℝ) * x10 + (1 : ℝ) * x11)) + (1 : ℝ) * (g0 * ((-1 : ℝ) * x0 + (-1 : ℝ) * x3 + (-3 : ℝ) * x4 + (-1 : ℝ) * x6 + (-2 : ℝ) * x7 + (-1 : ℝ) * x10 + (-1 : ℝ) * x11)) + (-1 : ℝ) * (g0 * ((-1 : ℝ) * x0 + (1 : ℝ) * x2 + (-3 : ℝ) * x4 + (1 : ℝ) * x6 + (1 : ℝ) * x9)) = 0

private theorem check8 : claim8 := by
  unfold claim8
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 g0
  ring

def claim9 : Prop :=
  ((1 : ℝ) * ((0 : ℝ))) = 0

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (-1 : ℝ) + (2 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (-1 : ℝ) + (3 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) + (-3 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (3 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (1 : ℝ) + (-3 : ℝ) * (0 : ℝ) + (1 : ℝ) * (-1 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (3 : ℝ) + (1 : ℝ) * (2 : ℝ) + (-1 : ℝ) * (-1 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (2 : ℝ) + (1 : ℝ) * (0 : ℝ) + (2 : ℝ) * (-1 : ℝ) + (2 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (3 : ℝ) + (1 : ℝ) * (0 : ℝ) + (3 : ℝ) * (-1 : ℝ) + (2 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (3 : ℝ) + (1 : ℝ) * (0 : ℝ) + (-3 : ℝ) * (-1 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (2 : ℝ) + (1 : ℝ) * (2 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (2 : ℝ) + (1 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (2 : ℝ) * (-1 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (2 : ℝ) + (1 : ℝ) * (0 : ℝ) + (3 : ℝ) * (0 : ℝ) + (2 : ℝ) * (-1 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (2 : ℝ) + (1 : ℝ) * (2 : ℝ) + (-3 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (1 : ℝ) + (-3 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (-1 : ℝ))) = 0

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

def claim27 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (1 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (-1 : ℝ))) = 0

private theorem check27 : claim27 := by
  unfold claim27
  norm_num

def claim28 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (1 : ℝ) * (-1 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (-3 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check29 : claim29 := by
  unfold claim29
  norm_num

def claim30 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (2 : ℝ) + (1 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (-2 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (-1 : ℝ))) = 0

private theorem check31 : claim31 := by
  unfold claim31
  norm_num

def claim32 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (0 : ℝ) + (3 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (1 : ℝ) * (-1 : ℝ))) = 0

private theorem check32 : claim32 := by
  unfold claim32
  norm_num

def claim33 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (3 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (-1 : ℝ) + (2 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check33 : claim33 := by
  unfold claim33
  norm_num

def claim34 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (-3 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (-2 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ))) = 0

private theorem check34 : claim34 := by
  unfold claim34
  norm_num

def claim35 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check35 : claim35 := by
  unfold claim35
  norm_num

def claim36 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (-1 : ℝ) + (1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check36 : claim36 := by
  unfold claim36
  norm_num

def claim37 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (2 : ℝ) + (2 : ℝ) * (0 : ℝ) + (2 : ℝ) * (-1 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check37 : claim37 := by
  unfold claim37
  norm_num

def claim38 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (2 : ℝ) + (3 : ℝ) * (0 : ℝ) + (2 : ℝ) * (-1 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check38 : claim38 := by
  unfold claim38
  norm_num

def claim39 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (2 : ℝ) + (3 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (2 : ℝ) * (-1 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check39 : claim39 := by
  unfold claim39
  norm_num

def claim40 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (2 : ℝ) + (-3 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (-2 : ℝ) * (-1 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ))) = 0

private theorem check40 : claim40 := by
  unfold claim40
  norm_num

def claim41 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check41 : claim41 := by
  unfold claim41
  norm_num

def claim42 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (3 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (-1 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check42 : claim42 := by
  unfold claim42
  norm_num

def claim43 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (-1 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check43 : claim43 := by
  unfold claim43
  norm_num

def claim44 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (0 : ℝ) + (3 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (-1 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check44 : claim44 := by
  unfold claim44
  norm_num

def claim45 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (-1 : ℝ))) = 0

private theorem check45 : claim45 := by
  unfold claim45
  norm_num

def claim46 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (1 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (-1 : ℝ))) = 0

private theorem check46 : claim46 := by
  unfold claim46
  norm_num

def claim47 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (2 : ℝ) + (1 : ℝ) * (0 : ℝ) + (2 : ℝ) * (-2 : ℝ) + (2 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (2 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check47 : claim47 := by
  unfold claim47
  norm_num

def claim48 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (3 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (2 : ℝ) + (1 : ℝ) * (0 : ℝ) + (3 : ℝ) * (-1 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (2 : ℝ) * (-2 : ℝ) + (2 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (2 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check48 : claim48 := by
  unfold claim48
  norm_num

def claim49 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (3 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (-3 : ℝ) * (-1 : ℝ) + (-1 : ℝ) * (-2 : ℝ) + (-2 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (2 : ℝ) + (-1 : ℝ) * (0 : ℝ))) = 0

private theorem check49 : claim49 := by
  unfold claim49
  norm_num

def claim50 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (2 : ℝ) + (1 : ℝ) * (-2 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check50 : claim50 := by
  unfold claim50
  norm_num

def claim51 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (2 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (-2 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ))) = 0

private theorem check51 : claim51 := by
  unfold claim51
  norm_num

def claim52 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (1 : ℝ) + (2 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (-1 : ℝ))) = 0

private theorem check52 : claim52 := by
  unfold claim52
  norm_num

def claim53 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (1 : ℝ) + (3 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (1 : ℝ) * (-1 : ℝ))) = 0

private theorem check53 : claim53 := by
  unfold claim53
  norm_num

def claim54 : Prop :=
  ((1 : ℝ) * ((1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (1 : ℝ) + (3 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (2 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (0 : ℝ) + (1 : ℝ) * (-1 : ℝ))) = 0

private theorem check54 : claim54 := by
  unfold claim54
  norm_num

def claim55 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (1 : ℝ) + (-3 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (-2 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (0 : ℝ) + (-1 : ℝ) * (-1 : ℝ))) = 0

private theorem check55 : claim55 := by
  unfold claim55
  norm_num

def claim56 : Prop :=
  (0 : ℝ) ≤ (0 : ℝ)

private theorem check56 : claim56 := by
  unfold claim56
  norm_num

def claim57 : Prop :=
  (0 : ℝ) ≤ (127043337670789684546777475411742140523248541816922171585710551344207/1319708814389691176850548123495628654171134440409326923919851951110000 : ℝ)

private theorem check57 : claim57 := by
  unfold claim57
  norm_num

def claim58 : Prop :=
  (0 : ℝ) ≤ (35523386600153367515433490836693899115063598786832779699190972721027/82481800899355698553159257718476790885695902525582932744990746944375 : ℝ)

private theorem check58 : claim58 := by
  unfold claim58
  norm_num

def claim59 : Prop :=
  (0 : ℝ) ≤ (101530916829664535291448091844834687788334138119196139061348981591221/329927203597422794212637030873907163542783610102331730979962987777500 : ℝ)

private theorem check59 : claim59 := by
  unfold claim59
  norm_num

def claim60 : Prop :=
  (-1 : ℝ) * (3 : ℝ) + (1 : ℝ) * (2 : ℝ) + (-1 : ℝ) * (-1 : ℝ) ≤ (0 : ℝ)

private theorem check60 : claim60 := by
  unfold claim60
  norm_num

def claim61 : Prop :=
  (1 : ℝ) * (3 : ℝ) + (-1 : ℝ) * (2 : ℝ) + (1 : ℝ) * (-1 : ℝ) ≤ (0 : ℝ)

private theorem check61 : claim61 := by
  unfold claim61
  norm_num

def claim62 : Prop :=
  (1 : ℝ) * (2 : ℝ) + (2 : ℝ) * (-1 : ℝ) ≤ (0 : ℝ)

private theorem check62 : claim62 := by
  unfold claim62
  norm_num

def claim63 : Prop :=
  (-1 : ℝ) * (2 : ℝ) + (-2 : ℝ) * (-1 : ℝ) ≤ (0 : ℝ)

private theorem check63 : claim63 := by
  unfold claim63
  norm_num

def claim64 : Prop :=
  (1 : ℝ) * (3 : ℝ) + (3 : ℝ) * (-1 : ℝ) ≤ (0 : ℝ)

private theorem check64 : claim64 := by
  unfold claim64
  norm_num

def claim65 : Prop :=
  (-1 : ℝ) * (3 : ℝ) + (-3 : ℝ) * (-1 : ℝ) ≤ (0 : ℝ)

private theorem check65 : claim65 := by
  unfold claim65
  norm_num

def claim66 : Prop :=
  (1 : ℝ) * (3 : ℝ) + (-1 : ℝ) * (2 : ℝ) + (3 : ℝ) * (-1 : ℝ) + (-1 : ℝ) * (-1 : ℝ) ≤ (-1 : ℝ)

private theorem check66 : claim66 := by
  unfold claim66
  norm_num

def claim67 : Prop :=
  (0 : ℝ) ≤ (1/100 : ℝ)

private theorem check67 : claim67 := by
  unfold claim67
  norm_num

def claim68 : Prop :=
  (1 : ℝ) * (3 : ℝ) + (1 : ℝ) * (2 : ℝ) + (3 : ℝ) * (-1 : ℝ) + (2 : ℝ) * (-1 : ℝ) ≤ (0 : ℝ)

private theorem check68 : claim68 := by
  unfold claim68
  norm_num

def claim69 : Prop :=
  (-1 : ℝ) * (3 : ℝ) + (-1 : ℝ) * (2 : ℝ) + (-3 : ℝ) * (-1 : ℝ) + (-2 : ℝ) * (-1 : ℝ) ≤ (0 : ℝ)

private theorem check69 : claim69 := by
  unfold claim69
  norm_num

def claim70 : Prop :=
  (-1 : ℝ) * (-1/100 : ℝ) ≤ (127043337670789684546777475411742140523248541816922171585710551344207/1319708814389691176850548123495628654171134440409326923919851951110000 : ℝ)

private theorem check70 : claim70 := by
  unfold claim70
  norm_num

def claim71 : Prop :=
  (1 : ℝ) * (-1/100 : ℝ) ≤ (127043337670789684546777475411742140523248541816922171585710551344207/1319708814389691176850548123495628654171134440409326923919851951110000 : ℝ)

private theorem check71 : claim71 := by
  unfold claim71
  norm_num

def claim72 : Prop :=
  (-1 : ℝ) * (-1/100 : ℝ) ≤ (35523386600153367515433490836693899115063598786832779699190972721027/82481800899355698553159257718476790885695902525582932744990746944375 : ℝ)

private theorem check72 : claim72 := by
  unfold claim72
  norm_num

def claim73 : Prop :=
  (1 : ℝ) * (-1/100 : ℝ) ≤ (35523386600153367515433490836693899115063598786832779699190972721027/82481800899355698553159257718476790885695902525582932744990746944375 : ℝ)

private theorem check73 : claim73 := by
  unfold claim73
  norm_num

def claim74 : Prop :=
  (1 : ℝ) * (-1/100 : ℝ) ≤ (101530916829664535291448091844834687788334138119196139061348981591221/329927203597422794212637030873907163542783610102331730979962987777500 : ℝ)

private theorem check74 : claim74 := by
  unfold claim74
  norm_num

def claim75 : Prop :=
  (-1 : ℝ) * (-1/100 : ℝ) ≤ (101530916829664535291448091844834687788334138119196139061348981591221/329927203597422794212637030873907163542783610102331730979962987777500 : ℝ)

private theorem check75 : claim75 := by
  unfold claim75
  norm_num

def claim76 : Prop :=
  (-1 : ℝ) * (-1/100 : ℝ) + (1 : ℝ) * (-1/100 : ℝ) ≤ (0 : ℝ)

private theorem check76 : claim76 := by
  unfold claim76
  norm_num

def claim77 : Prop :=
  (1 : ℝ) * (-1/100 : ℝ) + (-1 : ℝ) * (-1/100 : ℝ) ≤ (0 : ℝ)

private theorem check77 : claim77 := by
  unfold claim77
  norm_num

def claim78 : Prop :=
  (-1 : ℝ) * (-1/100 : ℝ) ≤ (1/100 : ℝ)

private theorem check78 : claim78 := by
  unfold claim78
  norm_num

def claim79 : Prop :=
  (1 : ℝ) * (-1/100 : ℝ) ≤ (1/100 : ℝ)

private theorem check79 : claim79 := by
  unfold claim79
  norm_num

def claim80 : Prop :=
  (1 : ℝ) * (-1/100 : ℝ) ≤ (-1/100 : ℝ)

private theorem check80 : claim80 := by
  unfold claim80
  norm_num

def claim81 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ, (1 : ℝ) * z2 + (1 : ℝ) * z3 + (2 : ℝ) * z6 + (2 : ℝ) * z7 + (1 : ℝ) * z9 + (1 : ℝ) * z10 + (1 : ℝ) * z11 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (-1 : ℝ) * z3 + (-3 : ℝ) * z4 + (-1 : ℝ) * z6 + (-2 : ℝ) * z7 + (-1 : ℝ) * z10 + (-1 : ℝ) * z11 ≤ (1/100 : ℝ) →
  (-1 : ℝ) * z0 + (1 : ℝ) * z2 + (-3 : ℝ) * z4 + (1 : ℝ) * z6 + (1 : ℝ) * z9 ≤ (1/100 : ℝ)

private theorem check81 : claim81 := by
  unfold claim81
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 h0 h1
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h1

def claim82 : Prop :=
  (-1 : ℝ) * (2 : ℝ) + (1 : ℝ) * (1 : ℝ) + (-1 : ℝ) * (-1 : ℝ) ≤ (0 : ℝ)

private theorem check82 : claim82 := by
  unfold claim82
  norm_num

def claim83 : Prop :=
  (1 : ℝ) * (2 : ℝ) + (-1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (-1 : ℝ) ≤ (0 : ℝ)

private theorem check83 : claim83 := by
  unfold claim83
  norm_num

def claim84 : Prop :=
  (1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) + (2 : ℝ) * (-1 : ℝ) ≤ (0 : ℝ)

private theorem check84 : claim84 := by
  unfold claim84
  norm_num

def claim85 : Prop :=
  (-1 : ℝ) * (1 : ℝ) + (-1 : ℝ) * (1 : ℝ) + (-2 : ℝ) * (-1 : ℝ) ≤ (0 : ℝ)

private theorem check85 : claim85 := by
  unfold claim85
  norm_num

def claim86 : Prop :=
  (1 : ℝ) * (2 : ℝ) + (1 : ℝ) * (1 : ℝ) + (3 : ℝ) * (-1 : ℝ) ≤ (0 : ℝ)

private theorem check86 : claim86 := by
  unfold claim86
  norm_num

def claim87 : Prop :=
  (-1 : ℝ) * (2 : ℝ) + (-1 : ℝ) * (1 : ℝ) + (-3 : ℝ) * (-1 : ℝ) ≤ (0 : ℝ)

private theorem check87 : claim87 := by
  unfold claim87
  norm_num

def claim88 : Prop :=
  (-1 : ℝ) * (2 : ℝ) + (1 : ℝ) * (-1 : ℝ) + (-3 : ℝ) * (-1 : ℝ) ≤ (0 : ℝ)

private theorem check88 : claim88 := by
  unfold claim88
  norm_num

def claim89 : Prop :=
  (1 : ℝ) * (2 : ℝ) + (-1 : ℝ) * (-1 : ℝ) + (3 : ℝ) * (-1 : ℝ) ≤ (0 : ℝ)

private theorem check89 : claim89 := by
  unfold claim89
  norm_num

def claim90 : Prop :=
  (1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (-1 : ℝ) ≤ (0 : ℝ)

private theorem check90 : claim90 := by
  unfold claim90
  norm_num

def claim91 : Prop :=
  (-1 : ℝ) * (1 : ℝ) + (-1 : ℝ) * (-1 : ℝ) ≤ (0 : ℝ)

private theorem check91 : claim91 := by
  unfold claim91
  norm_num

def claim92 : Prop :=
  (1 : ℝ) * (2 : ℝ) + (-1 : ℝ) * (1 : ℝ) + (3 : ℝ) * (-1 : ℝ) + (-1 : ℝ) * (-1 : ℝ) ≤ (-1 : ℝ)

private theorem check92 : claim92 := by
  unfold claim92
  norm_num

def claim93 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℝ, (-1 : ℝ) * z0 + (1 : ℝ) * z1 + (-3 : ℝ) * z4 + (1 : ℝ) * z5 + (1 : ℝ) * z8 ≤ (0 : ℝ) →
  (-1 : ℝ) * z1 + (1 : ℝ) * z2 + (-1 : ℝ) * z5 + (1 : ℝ) * z6 + (-1 : ℝ) * z8 + (1 : ℝ) * z9 ≤ (1/100 : ℝ) →
  (-1 : ℝ) * z0 + (1 : ℝ) * z2 + (-3 : ℝ) * z4 + (1 : ℝ) * z6 + (1 : ℝ) * z9 ≤ (1/100 : ℝ)

private theorem check93 : claim93 := by
  unfold claim93
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 h0 h1
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h1

def claim94 : Prop :=
  (1 : ℝ) * (5281127179338526382365194601933155918298309292425312976435134414227089/263941762877938235370109624699125730834226888081865384783970390222000 : ℝ) + (-1 : ℝ) * (473026759157296904768696251612017471581823665857161443666918864995081/16496360179871139710631851543695358177139180505116586548998149388875 : ℝ) + (1 : ℝ) * (801502685085929279323241737490325030368441391915049564759154284263863/263941762877938235370109624699125730834226888081865384783970390222000 : ℝ) + (3587452367559947351979981740510254351082821381618629222105322302231653/659854407194845588425274061747814327085567220204663461959925975555000 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check94 : claim94 := by
  unfold claim94
  norm_num

def claim95 : Prop :=
  (-1 : ℝ) * (5281127179338526382365194601933155918298309292425312976435134414227089/263941762877938235370109624699125730834226888081865384783970390222000 : ℝ) + (1 : ℝ) * (473026759157296904768696251612017471581823665857161443666918864995081/16496360179871139710631851543695358177139180505116586548998149388875 : ℝ) + (-1 : ℝ) * (801502685085929279323241737490325030368441391915049564759154284263863/263941762877938235370109624699125730834226888081865384783970390222000 : ℝ) + (-185724785261536851826337960796099824580303496171777569684551642678793/32992720359742279421263703087390716354278361010233173097996298777750 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check95 : claim95 := by
  unfold claim95
  norm_num

def claim96 : Prop :=
  (-1 : ℝ) * (473026759157296904768696251612017471581823665857161443666918864995081/16496360179871139710631851543695358177139180505116586548998149388875 : ℝ) + (473026759157296904768696251612017471581823665857161443666918864995081/16496360179871139710631851543695358177139180505116586548998149388875 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check96 : claim96 := by
  unfold claim96
  norm_num

def claim97 : Prop :=
  (1 : ℝ) * (473026759157296904768696251612017471581823665857161443666918864995081/16496360179871139710631851543695358177139180505116586548998149388875 : ℝ) + (-473026759157296904768696251612017471581823665857161443666918864995081/16496360179871139710631851543695358177139180505116586548998149388875 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check97 : claim97 := by
  unfold claim97
  norm_num

def claim98 : Prop :=
  (1 : ℝ) * (5281127179338526382365194601933155918298309292425312976435134414227089/263941762877938235370109624699125730834226888081865384783970390222000 : ℝ) + (-1 : ℝ) * (473026759157296904768696251612017471581823665857161443666918864995081/16496360179871139710631851543695358177139180505116586548998149388875 : ℝ) + (1 : ℝ) * (801502685085929279323241737490325030368441391915049564759154284263863/263941762877938235370109624699125730834226888081865384783970390222000 : ℝ) + (185724785261536851826337960796099824580303496171777569684551642678793/32992720359742279421263703087390716354278361010233173097996298777750 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check98 : claim98 := by
  unfold claim98
  norm_num

def claim99 : Prop :=
  (-1 : ℝ) * (5281127179338526382365194601933155918298309292425312976435134414227089/263941762877938235370109624699125730834226888081865384783970390222000 : ℝ) + (1 : ℝ) * (473026759157296904768696251612017471581823665857161443666918864995081/16496360179871139710631851543695358177139180505116586548998149388875 : ℝ) + (-1 : ℝ) * (801502685085929279323241737490325030368441391915049564759154284263863/263941762877938235370109624699125730834226888081865384783970390222000 : ℝ) + (-1070717472708297729193423767327274719361771876006218967219522104278073/164963601798711397106318515436953581771391805051165865489981493888750 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check99 : claim99 := by
  unfold claim99
  norm_num

def claim100 : Prop :=
  (-1 : ℝ) * (5281127179338526382365194601933155918298309292425312976435134414227089/263941762877938235370109624699125730834226888081865384783970390222000 : ℝ) + (-3 : ℝ) * (801502685085929279323241737490325030368441391915049564759154284263863/263941762877938235370109624699125730834226888081865384783970390222000 : ℝ) + (3842817617298157110167459907202065504701816734085230835356298633509339/131970881438969117685054812349562865417113444040932692391985195111000 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check100 : claim100 := by
  unfold claim100
  norm_num

def claim101 : Prop :=
  (1 : ℝ) * (5281127179338526382365194601933155918298309292425312976435134414227089/263941762877938235370109624699125730834226888081865384783970390222000 : ℝ) + (3 : ℝ) * (801502685085929279323241737490325030368441391915049564759154284263863/263941762877938235370109624699125730834226888081865384783970390222000 : ℝ) + (-19620211753809443692003091903389666274662420222902938733026889093911579/659854407194845588425274061747814327085567220204663461959925975555000 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check101 : claim101 := by
  unfold claim101
  norm_num

def claim102 : Prop :=
  (1 : ℝ) * (5281127179338526382365194601933155918298309292425312976435134414227089/263941762877938235370109624699125730834226888081865384783970390222000 : ℝ) + (-1 : ℝ) * (15335786281347542463717129406829765740819238854325594375347962675736931/659854407194845588425274061747814327085567220204663461959925975555000 : ℝ) + (3 : ℝ) * (801502685085929279323241737490325030368441391915049564759154284263863/263941762877938235370109624699125730834226888081865384783970390222000 : ℝ) + (-969575451285810771780042532295140445672461204025139950358382622952441/164963601798711397106318515436953581771391805051165865489981493888750 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check102 : claim102 := by
  unfold claim102
  norm_num

def claim103 : Prop :=
  (-1 : ℝ) * (5281127179338526382365194601933155918298309292425312976435134414227089/263941762877938235370109624699125730834226888081865384783970390222000 : ℝ) + (1 : ℝ) * (15335786281347542463717129406829765740819238854325594375347962675736931/659854407194845588425274061747814327085567220204663461959925975555000 : ℝ) + (-3 : ℝ) * (801502685085929279323241737490325030368441391915049564759154284263863/263941762877938235370109624699125730834226888081865384783970390222000 : ℝ) + (969575451285810771780042532295140445672461204025139950358382622952441/164963601798711397106318515436953581771391805051165865489981493888750 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check103 : claim103 := by
  unfold claim103
  norm_num

def claim104 : Prop :=
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ)

private theorem check104 : claim104 := by
  unfold claim104
  norm_num

def claim105 : Prop :=
  True

private theorem check105 : claim105 := by
  unfold claim105
  trivial

def claim106 : Prop :=
  (1 : ℝ) * (185724785261536851826337960796099824580303496171777569684551642678793/32992720359742279421263703087390716354278361010233173097996298777750 : ℝ) ≤ (185724785261536851826337960796099824580303496171777569684551642678793/32992720359742279421263703087390716354278361010233173097996298777750 : ℝ)

private theorem check106 : claim106 := by
  unfold claim106
  norm_num

def claim107 : Prop :=
  (-1 : ℝ) * (185724785261536851826337960796099824580303496171777569684551642678793/32992720359742279421263703087390716354278361010233173097996298777750 : ℝ) ≤ (-3587452367559947351979981740510254351082821381618629222105322302231653/659854407194845588425274061747814327085567220204663461959925975555000 : ℝ)

private theorem check107 : claim107 := by
  unfold claim107
  norm_num

def claim108 : Prop :=
  (1 : ℝ) * (473026759157296904768696251612017471581823665857161443666918864995081/16496360179871139710631851543695358177139180505116586548998149388875 : ℝ) ≤ (473026759157296904768696251612017471581823665857161443666918864995081/16496360179871139710631851543695358177139180505116586548998149388875 : ℝ)

private theorem check108 : claim108 := by
  unfold claim108
  norm_num

def claim109 : Prop :=
  (-1 : ℝ) * (473026759157296904768696251612017471581823665857161443666918864995081/16496360179871139710631851543695358177139180505116586548998149388875 : ℝ) ≤ (-473026759157296904768696251612017471581823665857161443666918864995081/16496360179871139710631851543695358177139180505116586548998149388875 : ℝ)

private theorem check109 : claim109 := by
  unfold claim109
  norm_num

def claim110 : Prop :=
  (1 : ℝ) * (185724785261536851826337960796099824580303496171777569684551642678793/32992720359742279421263703087390716354278361010233173097996298777750 : ℝ) ≤ (1070717472708297729193423767327274719361771876006218967219522104278073/164963601798711397106318515436953581771391805051165865489981493888750 : ℝ)

private theorem check110 : claim110 := by
  unfold claim110
  norm_num

def claim111 : Prop :=
  (-1 : ℝ) * (185724785261536851826337960796099824580303496171777569684551642678793/32992720359742279421263703087390716354278361010233173097996298777750 : ℝ) ≤ (-185724785261536851826337960796099824580303496171777569684551642678793/32992720359742279421263703087390716354278361010233173097996298777750 : ℝ)

private theorem check111 : claim111 := by
  unfold claim111
  norm_num

def claim112 : Prop :=
  (1 : ℝ) * (3842817617298157110167459907202065504701816734085230835356298633509339/131970881438969117685054812349562865417113444040932692391985195111000 : ℝ) ≤ (19620211753809443692003091903389666274662420222902938733026889093911579/659854407194845588425274061747814327085567220204663461959925975555000 : ℝ)

private theorem check112 : claim112 := by
  unfold claim112
  norm_num

def claim113 : Prop :=
  (-1 : ℝ) * (3842817617298157110167459907202065504701816734085230835356298633509339/131970881438969117685054812349562865417113444040932692391985195111000 : ℝ) ≤ (-3842817617298157110167459907202065504701816734085230835356298633509339/131970881438969117685054812349562865417113444040932692391985195111000 : ℝ)

private theorem check113 : claim113 := by
  unfold claim113
  norm_num

def claim114 : Prop :=
  (1 : ℝ) * (-969575451285810771780042532295140445672461204025139950358382622952441/164963601798711397106318515436953581771391805051165865489981493888750 : ℝ) ≤ (-969575451285810771780042532295140445672461204025139950358382622952441/164963601798711397106318515436953581771391805051165865489981493888750 : ℝ)

private theorem check114 : claim114 := by
  unfold claim114
  norm_num

def claim115 : Prop :=
  (-1 : ℝ) * (-969575451285810771780042532295140445672461204025139950358382622952441/164963601798711397106318515436953581771391805051165865489981493888750 : ℝ) ≤ (969575451285810771780042532295140445672461204025139950358382622952441/164963601798711397106318515436953581771391805051165865489981493888750 : ℝ)

private theorem check115 : claim115 := by
  unfold claim115
  norm_num

def claim116 : Prop :=
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ)

private theorem check116 : claim116 := by
  unfold claim116
  norm_num

def claim117 : Prop :=
  (-1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check117 : claim117 := by
  unfold claim117
  norm_num

def claim118 : Prop :=
  (-1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check118 : claim118 := by
  unfold claim118
  norm_num

def claim119 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 : ℝ, (1 : ℝ) * z13 ≤ (1 : ℝ) →
  (1 : ℝ) * z13 ≤ (1 : ℝ)

private theorem check119 : claim119 := by
  unfold claim119
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 h0
  linear_combination (1 : ℝ) * h0

def claim120 : Prop :=
  (1 : ℝ) * (-3 : ℝ) + (-1 : ℝ) * (-2 : ℝ) + (1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check120 : claim120 := by
  unfold claim120
  norm_num

def claim121 : Prop :=
  (-1 : ℝ) * (-3 : ℝ) + (1 : ℝ) * (-2 : ℝ) + (-1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check121 : claim121 := by
  unfold claim121
  norm_num

def claim122 : Prop :=
  (-1 : ℝ) * (-2 : ℝ) + (-2 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check122 : claim122 := by
  unfold claim122
  norm_num

def claim123 : Prop :=
  (1 : ℝ) * (-2 : ℝ) + (2 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check123 : claim123 := by
  unfold claim123
  norm_num

def claim124 : Prop :=
  (-1 : ℝ) * (-3 : ℝ) + (-3 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check124 : claim124 := by
  unfold claim124
  norm_num

def claim125 : Prop :=
  (1 : ℝ) * (-3 : ℝ) + (3 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check125 : claim125 := by
  unfold claim125
  norm_num

def claim126 : Prop :=
  (-1 : ℝ) * (-3 : ℝ) + (1 : ℝ) * (-2 : ℝ) + (-3 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ)

private theorem check126 : claim126 := by
  unfold claim126
  norm_num

theorem constraints : ((((((claim0 ∧ (claim1 ∧ claim2)) ∧ ((claim3 ∧ claim4) ∧ (claim5 ∧ claim6))) ∧ (((claim7 ∧ claim8) ∧ (claim9 ∧ claim10)) ∧ ((claim11 ∧ claim12) ∧ (claim13 ∧ claim14)))) ∧ ((((claim15 ∧ claim16) ∧ (claim17 ∧ claim18)) ∧ ((claim19 ∧ claim20) ∧ (claim21 ∧ claim22))) ∧ (((claim23 ∧ claim24) ∧ (claim25 ∧ claim26)) ∧ ((claim27 ∧ claim28) ∧ (claim29 ∧ claim30))))) ∧ (((((claim31 ∧ claim32) ∧ (claim33 ∧ claim34)) ∧ ((claim35 ∧ claim36) ∧ (claim37 ∧ claim38))) ∧ (((claim39 ∧ claim40) ∧ (claim41 ∧ claim42)) ∧ ((claim43 ∧ claim44) ∧ (claim45 ∧ claim46)))) ∧ ((((claim47 ∧ claim48) ∧ (claim49 ∧ claim50)) ∧ ((claim51 ∧ claim52) ∧ (claim53 ∧ claim54))) ∧ (((claim55 ∧ claim56) ∧ (claim57 ∧ claim58)) ∧ ((claim59 ∧ claim60) ∧ (claim61 ∧ claim62)))))) ∧ ((((((claim63 ∧ claim64) ∧ (claim65 ∧ claim66)) ∧ ((claim67 ∧ claim68) ∧ (claim69 ∧ claim70))) ∧ (((claim71 ∧ claim72) ∧ (claim73 ∧ claim74)) ∧ ((claim75 ∧ claim76) ∧ (claim77 ∧ claim78)))) ∧ ((((claim79 ∧ claim80) ∧ (claim81 ∧ claim82)) ∧ ((claim83 ∧ claim84) ∧ (claim85 ∧ claim86))) ∧ (((claim87 ∧ claim88) ∧ (claim89 ∧ claim90)) ∧ ((claim91 ∧ claim92) ∧ (claim93 ∧ claim94))))) ∧ (((((claim95 ∧ claim96) ∧ (claim97 ∧ claim98)) ∧ ((claim99 ∧ claim100) ∧ (claim101 ∧ claim102))) ∧ (((claim103 ∧ claim104) ∧ (claim105 ∧ claim106)) ∧ ((claim107 ∧ claim108) ∧ (claim109 ∧ claim110)))) ∧ ((((claim111 ∧ claim112) ∧ (claim113 ∧ claim114)) ∧ ((claim115 ∧ claim116) ∧ (claim117 ∧ claim118))) ∧ (((claim119 ∧ claim120) ∧ (claim121 ∧ claim122)) ∧ ((claim123 ∧ claim124) ∧ (claim125 ∧ claim126))))))) :=
  ⟨⟨⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨⟨check3, check4⟩, ⟨check5, check6⟩⟩⟩, ⟨⟨⟨check7, check8⟩, ⟨check9, check10⟩⟩, ⟨⟨check11, check12⟩, ⟨check13, check14⟩⟩⟩⟩, ⟨⟨⟨⟨check15, check16⟩, ⟨check17, check18⟩⟩, ⟨⟨check19, check20⟩, ⟨check21, check22⟩⟩⟩, ⟨⟨⟨check23, check24⟩, ⟨check25, check26⟩⟩, ⟨⟨check27, check28⟩, ⟨check29, check30⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check31, check32⟩, ⟨check33, check34⟩⟩, ⟨⟨check35, check36⟩, ⟨check37, check38⟩⟩⟩, ⟨⟨⟨check39, check40⟩, ⟨check41, check42⟩⟩, ⟨⟨check43, check44⟩, ⟨check45, check46⟩⟩⟩⟩, ⟨⟨⟨⟨check47, check48⟩, ⟨check49, check50⟩⟩, ⟨⟨check51, check52⟩, ⟨check53, check54⟩⟩⟩, ⟨⟨⟨check55, check56⟩, ⟨check57, check58⟩⟩, ⟨⟨check59, check60⟩, ⟨check61, check62⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨check63, check64⟩, ⟨check65, check66⟩⟩, ⟨⟨check67, check68⟩, ⟨check69, check70⟩⟩⟩, ⟨⟨⟨check71, check72⟩, ⟨check73, check74⟩⟩, ⟨⟨check75, check76⟩, ⟨check77, check78⟩⟩⟩⟩, ⟨⟨⟨⟨check79, check80⟩, ⟨check81, check82⟩⟩, ⟨⟨check83, check84⟩, ⟨check85, check86⟩⟩⟩, ⟨⟨⟨check87, check88⟩, ⟨check89, check90⟩⟩, ⟨⟨check91, check92⟩, ⟨check93, check94⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check95, check96⟩, ⟨check97, check98⟩⟩, ⟨⟨check99, check100⟩, ⟨check101, check102⟩⟩⟩, ⟨⟨⟨check103, check104⟩, ⟨check105, check106⟩⟩, ⟨⟨check107, check108⟩, ⟨check109, check110⟩⟩⟩⟩, ⟨⟨⟨⟨check111, check112⟩, ⟨check113, check114⟩⟩, ⟨⟨check115, check116⟩, ⟨check117, check118⟩⟩⟩, ⟨⟨⟨check119, check120⟩, ⟨check121, check122⟩⟩, ⟨⟨check123, check124⟩, ⟨check125, check126⟩⟩⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Coherence.perspective
#print axioms Coherence.perturb
#print axioms Coherence.infer
#print axioms Coherence.mix
#print axioms Coherence.triangle
#print axioms Coherence.two_worlds
#print axioms Coherence.composition
#print axioms Campaign.error
