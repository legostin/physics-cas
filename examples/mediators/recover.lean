-- Exact claims about the compiled inequalities over real coefficients.
-- Physical assumptions, the data and construction of the matrix are external.
import PhysicsCAS

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  0 < (1/1000000 : ℝ) ∧
  0 < (1/500000 : ℝ) ∧
  (0 : ℝ) ≤ (1/1000000 : ℝ) + (1/500000 : ℝ) ∧
  (1/1000000 : ℝ) + (1/500000 : ℝ) ≤ (1/250000 : ℝ) ∧
  (1/1000000 : ℝ) * ((-500000 : ℝ) * (1 : ℝ) * (1 : ℝ)) + (1/1000000 : ℝ) * ((-500000 : ℝ) * (-1 : ℝ) * (-1 : ℝ)) ≤ (-1 : ℝ) ∧
  (1/1000000 : ℝ) * ((500000 : ℝ) * (1 : ℝ) * (1 : ℝ)) + (1/1000000 : ℝ) * ((500000 : ℝ) * (-1 : ℝ) * (-1 : ℝ)) ≤ (1 : ℝ) ∧
  (1/1000000 : ℝ) * ((1000000 : ℝ) * (0 : ℝ) * (0 : ℝ)) + (1/1000000 : ℝ) * ((-1000000 : ℝ) * (1 : ℝ) * (1 : ℝ)) ≤ (-1 : ℝ) ∧
  (1/1000000 : ℝ) * ((-1000000 : ℝ) * (0 : ℝ) * (0 : ℝ)) + (1/1000000 : ℝ) * ((1000000 : ℝ) * (1 : ℝ) * (1 : ℝ)) ≤ (1 : ℝ) ∧
  (1/1000000 : ℝ) * ((1000000 : ℝ) * (0 : ℝ) * (1 : ℝ)) + (1/1000000 : ℝ) * ((-1000000 : ℝ) * (1 : ℝ) * (-1 : ℝ)) ≤ (1 : ℝ) ∧
  (1/1000000 : ℝ) * ((-1000000 : ℝ) * (0 : ℝ) * (1 : ℝ)) + (1/1000000 : ℝ) * ((1000000 : ℝ) * (1 : ℝ) * (-1 : ℝ)) ≤ (-1 : ℝ) ∧
  (1/1000000 : ℝ) * ((1000000 : ℝ) * (1 : ℝ) * (1 : ℝ)) + (1/1000000 : ℝ) * ((-1000000 : ℝ) * (-1 : ℝ) * (-1 : ℝ)) ≤ (0 : ℝ) ∧
  (1/1000000 : ℝ) * ((-1000000 : ℝ) * (1 : ℝ) * (1 : ℝ)) + (1/1000000 : ℝ) * ((1000000 : ℝ) * (-1 : ℝ) * (-1 : ℝ)) ≤ (0 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  0 < (1 : ℝ) ∧
  (1 : ℝ) * (-1 : ℝ) < (0 : ℝ) * (0 : ℝ) ∧
  (1 : ℝ) * (-1 : ℝ) < (0 : ℝ) * (1/250000 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  ∀ z0 : ℝ, (0 : ℝ) * (z0^2) ≤ (1 : ℝ) * ((0 : ℝ))

private theorem check2 : claim2 := by
  unfold claim2
  intro z0
  exact le_of_eq (by ring)

def claim3 : Prop :=
  0 < (1 : ℝ) ∧
  (1 : ℝ) * (-1 : ℝ) < (0 : ℝ) * (0 : ℝ) ∧
  (1 : ℝ) * (-1 : ℝ) < (0 : ℝ) * (1/250000 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  ∀ z0 : ℝ, (0 : ℝ) * (z0^2) ≤ (1 : ℝ) * ((0 : ℝ))

private theorem check4 : claim4 := by
  unfold claim4
  intro z0
  exact le_of_eq (by ring)

def claim5 : Prop :=
  0 < (1 : ℝ) ∧
  (1 : ℝ) * (-1 : ℝ) < (0 : ℝ) * (0 : ℝ) ∧
  (1 : ℝ) * (-1 : ℝ) < (0 : ℝ) * (1/250000 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  ∀ z0 : ℝ, (0 : ℝ) * (z0^2) ≤ (1 : ℝ) * ((0 : ℝ))

private theorem check6 : claim6 := by
  unfold claim6
  intro z0
  exact le_of_eq (by ring)

def claim7 : Prop :=
  0 < (1 : ℝ) ∧
  (1 : ℝ) * (-1 : ℝ) < (0 : ℝ) * (0 : ℝ) ∧
  (1 : ℝ) * (-1 : ℝ) < (0 : ℝ) * (1/250000 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  ∀ z0 : ℝ, (0 : ℝ) * (z0^2) ≤ (1 : ℝ) * ((0 : ℝ))

private theorem check8 : claim8 := by
  unfold claim8
  intro z0
  exact le_of_eq (by ring)

def claim9 : Prop :=
  0 < (2/3 : ℝ) ∧
  0 < (1/3 : ℝ) ∧
  (2/3 : ℝ) * (-1 : ℝ) + (1/3 : ℝ) * (0 : ℝ) < (0 : ℝ) * (0 : ℝ) ∧
  (2/3 : ℝ) * (-1 : ℝ) + (1/3 : ℝ) * (0 : ℝ) < (0 : ℝ) * (1/250000 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  ∀ z0 z1 : ℝ, (0 : ℝ) * (z0^2 + z1^2) ≤ (2/3 : ℝ) * ((-500000 : ℝ) * z1 * z1) + (1/3 : ℝ) * ((1000000 : ℝ) * z1 * z1)

private theorem check10 : claim10 := by
  unfold claim10
  intro z0 z1
  exact le_of_eq (by ring)

def claim11 : Prop :=
  0 < (1 : ℝ) ∧
  (1 : ℝ) * (-1 : ℝ) < (0 : ℝ) * (0 : ℝ) ∧
  (1 : ℝ) * (-1 : ℝ) < (0 : ℝ) * (1/250000 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  ∀ z0 : ℝ, (0 : ℝ) * (z0^2) ≤ (1 : ℝ) * ((0 : ℝ))

private theorem check12 : claim12 := by
  unfold claim12
  intro z0
  exact le_of_eq (by ring)

def claim13 : Prop :=
  ∀ z0 : ℝ, (0 : ℝ) * (z0^2) ≤ (1 : ℝ) * ((0 : ℝ))

private theorem check13 : claim13 := by
  unfold claim13
  intro z0
  exact le_of_eq (by ring)

def claim14 : Prop :=
  0 < (1 : ℝ) ∧
  (1 : ℝ) * (-1 : ℝ) < (0 : ℝ) * (0 : ℝ) ∧
  (1 : ℝ) * (-1 : ℝ) < (0 : ℝ) * (1/250000 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  ∀ z0 : ℝ, (0 : ℝ) * (z0^2) ≤ (1 : ℝ) * ((0 : ℝ))

private theorem check15 : claim15 := by
  unfold claim15
  intro z0
  exact le_of_eq (by ring)

def claim16 : Prop :=
  ∀ z0 : ℝ, (0 : ℝ) * (z0^2) ≤ (1 : ℝ) * ((0 : ℝ))

private theorem check16 : claim16 := by
  unfold claim16
  intro z0
  exact le_of_eq (by ring)

def claim17 : Prop :=
  0 < (1 : ℝ) ∧
  (1 : ℝ) * (-1 : ℝ) < (0 : ℝ) * (0 : ℝ) ∧
  (1 : ℝ) * (-1 : ℝ) < (0 : ℝ) * (1/250000 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  ∀ z0 : ℝ, (0 : ℝ) * (z0^2) ≤ (1 : ℝ) * ((0 : ℝ))

private theorem check18 : claim18 := by
  unfold claim18
  intro z0
  exact le_of_eq (by ring)

def claim19 : Prop :=
  ∀ z0 : ℝ, (0 : ℝ) * (z0^2) ≤ (1 : ℝ) * ((1000000 : ℝ) * z0 * z0)

private theorem check19 : claim19 := by
  unfold claim19
  intro z0
  rw [show (1 : ℝ) * ((1000000 : ℝ) * z0 * z0) = (0 : ℝ) * (z0^2) + ((1/1000000 : ℝ) * ((1000000 : ℝ) * z0)^2) by ring]
  exact le_add_of_nonneg_right (by positivity)

def claim20 : Prop :=
  0 < (1 : ℝ) ∧
  (1 : ℝ) * (-1 : ℝ) < (0 : ℝ) * (0 : ℝ) ∧
  (1 : ℝ) * (-1 : ℝ) < (0 : ℝ) * (1/250000 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  ∀ z0 : ℝ, (0 : ℝ) * (z0^2) ≤ (1 : ℝ) * ((0 : ℝ))

private theorem check21 : claim21 := by
  unfold claim21
  intro z0
  exact le_of_eq (by ring)

def claim22 : Prop :=
  ∀ z0 : ℝ, (0 : ℝ) * (z0^2) ≤ (1 : ℝ) * ((0 : ℝ))

private theorem check22 : claim22 := by
  unfold claim22
  intro z0
  exact le_of_eq (by ring)

def claim23 : Prop :=
  0 < (1 : ℝ) ∧
  (1 : ℝ) * (-1 : ℝ) < (0 : ℝ) * (0 : ℝ) ∧
  (1 : ℝ) * (-1 : ℝ) < (0 : ℝ) * (1/250000 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  ∀ z0 z1 : ℝ, (0 : ℝ) * (z0^2 + z1^2) ≤ (1 : ℝ) * ((1000000 : ℝ) * z0 * z0)

private theorem check24 : claim24 := by
  unfold claim24
  intro z0 z1
  rw [show (1 : ℝ) * ((1000000 : ℝ) * z0 * z0) = (0 : ℝ) * (z0^2 + z1^2) + ((1/1000000 : ℝ) * ((1000000 : ℝ) * z0)^2) by ring]
  exact le_add_of_nonneg_right (by positivity)

def claim25 : Prop :=
  0 < (2/3 : ℝ) ∧
  0 < (1/3 : ℝ) ∧
  (2/3 : ℝ) * (-1 : ℝ) + (1/3 : ℝ) * (0 : ℝ) < (0 : ℝ) * (0 : ℝ) ∧
  (2/3 : ℝ) * (-1 : ℝ) + (1/3 : ℝ) * (0 : ℝ) < (0 : ℝ) * (1/250000 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  ∀ z0 z1 : ℝ, (0 : ℝ) * (z0^2 + z1^2) ≤ (2/3 : ℝ) * ((-500000 : ℝ) * z1 * z1) + (1/3 : ℝ) * ((1000000 : ℝ) * z1 * z1)

private theorem check26 : claim26 := by
  unfold claim26
  intro z0 z1
  exact le_of_eq (by ring)

def claim27 : Prop :=
  ∀ z0 : ℝ, (0 : ℝ) * (z0^2) ≤ (2/3 : ℝ) * ((0 : ℝ)) + (1/3 : ℝ) * ((0 : ℝ))

private theorem check27 : claim27 := by
  unfold claim27
  intro z0
  exact le_of_eq (by ring)

def claim28 : Prop :=
  0 < (1/1000000 : ℝ) ∧
  0 < (1/500000 : ℝ) ∧
  (0 : ℝ) ≤ (1/1000000 : ℝ) + (1/500000 : ℝ) ∧
  (1/1000000 : ℝ) + (1/500000 : ℝ) ≤ (1/250000 : ℝ) ∧
  (1/1000000 : ℝ) * ((-500000 : ℝ) * (1 : ℝ) * (1 : ℝ)) + (1/1000000 : ℝ) * ((-500000 : ℝ) * (-1 : ℝ) * (-1 : ℝ)) ≤ (-1 : ℝ) ∧
  (1/1000000 : ℝ) * ((500000 : ℝ) * (1 : ℝ) * (1 : ℝ)) + (1/1000000 : ℝ) * ((500000 : ℝ) * (-1 : ℝ) * (-1 : ℝ)) ≤ (1 : ℝ) ∧
  (1/1000000 : ℝ) * ((0 : ℝ)) + (1/1000000 : ℝ) * ((-1000000 : ℝ) * (1 : ℝ) * (1 : ℝ)) ≤ (-1 : ℝ) ∧
  (1/1000000 : ℝ) * ((0 : ℝ)) + (1/1000000 : ℝ) * ((1000000 : ℝ) * (1 : ℝ) * (1 : ℝ)) ≤ (1 : ℝ) ∧
  (1/1000000 : ℝ) * ((0 : ℝ)) + (1/1000000 : ℝ) * ((-1000000 : ℝ) * (1 : ℝ) * (-1 : ℝ)) ≤ (1 : ℝ) ∧
  (1/1000000 : ℝ) * ((0 : ℝ)) + (1/1000000 : ℝ) * ((1000000 : ℝ) * (1 : ℝ) * (-1 : ℝ)) ≤ (-1 : ℝ) ∧
  (1/1000000 : ℝ) * ((1000000 : ℝ) * (1 : ℝ) * (1 : ℝ)) + (1/1000000 : ℝ) * ((-1000000 : ℝ) * (-1 : ℝ) * (-1 : ℝ)) ≤ (0 : ℝ) ∧
  (1/1000000 : ℝ) * ((-1000000 : ℝ) * (1 : ℝ) * (1 : ℝ)) + (1/1000000 : ℝ) * ((1000000 : ℝ) * (-1 : ℝ) * (-1 : ℝ)) ≤ (0 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  0 < (2/3 : ℝ) ∧
  0 < (1/3 : ℝ) ∧
  (2/3 : ℝ) * (-1 : ℝ) + (1/3 : ℝ) * (0 : ℝ) < (0 : ℝ) * (0 : ℝ) ∧
  (2/3 : ℝ) * (-1 : ℝ) + (1/3 : ℝ) * (0 : ℝ) < (0 : ℝ) * (1/250000 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  norm_num

def claim30 : Prop :=
  ∀ z0 : ℝ, (0 : ℝ) * (z0^2) ≤ (2/3 : ℝ) * ((0 : ℝ)) + (1/3 : ℝ) * ((0 : ℝ))

private theorem check30 : claim30 := by
  unfold claim30
  intro z0
  exact le_of_eq (by ring)

def claim31 : Prop :=
  ∀ z0 z1 : ℝ, (0 : ℝ) * (z0^2 + z1^2) ≤ (2/3 : ℝ) * ((-500000 : ℝ) * z1 * z1) + (1/3 : ℝ) * ((1000000 : ℝ) * z1 * z1)

private theorem check31 : claim31 := by
  unfold claim31
  intro z0 z1
  exact le_of_eq (by ring)

def claim32 : Prop :=
  0 < (1 : ℝ) ∧
  (1 : ℝ) * (-1 : ℝ) < (0 : ℝ) * (0 : ℝ) ∧
  (1 : ℝ) * (-1 : ℝ) < (0 : ℝ) * (1/250000 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  norm_num

def claim33 : Prop :=
  ∀ z0 : ℝ, (0 : ℝ) * (z0^2) ≤ (1 : ℝ) * ((0 : ℝ))

private theorem check33 : claim33 := by
  unfold claim33
  intro z0
  exact le_of_eq (by ring)

def claim34 : Prop :=
  ∀ z0 z1 : ℝ, (0 : ℝ) * (z0^2 + z1^2) ≤ (1 : ℝ) * ((1000000 : ℝ) * z0 * z0)

private theorem check34 : claim34 := by
  unfold claim34
  intro z0 z1
  rw [show (1 : ℝ) * ((1000000 : ℝ) * z0 * z0) = (0 : ℝ) * (z0^2 + z1^2) + ((1/1000000 : ℝ) * ((1000000 : ℝ) * z0)^2) by ring]
  exact le_add_of_nonneg_right (by positivity)

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 ∧ claim4 ∧ claim5 ∧ claim6 ∧ claim7 ∧ claim8 ∧ claim9 ∧ claim10 ∧ claim11 ∧ claim12 ∧ claim13 ∧ claim14 ∧ claim15 ∧ claim16 ∧ claim17 ∧ claim18 ∧ claim19 ∧ claim20 ∧ claim21 ∧ claim22 ∧ claim23 ∧ claim24 ∧ claim25 ∧ claim26 ∧ claim27 ∧ claim28 ∧ claim29 ∧ claim30 ∧ claim31 ∧ claim32 ∧ claim33 ∧ claim34 :=
  ⟨check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14, check15, check16, check17, check18, check19, check20, check21, check22, check23, check24, check25, check26, check27, check28, check29, check30, check31, check32, check33, check34⟩

end Generated
#print axioms Generated.constraints
