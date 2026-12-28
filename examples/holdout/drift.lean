-- Selected fixed and offset tests, compiled intercepts or slope coverage.
-- Data reduction, phase enclosures and construction of interval endpoints are external.
import PhysicsCAS.Holdout

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  0 ≤ (0 : ℝ) ∧ (0 : ℝ)^2+(0 : ℝ)^2 ≤ (0 : ℝ)^2

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  (240 : ℝ)*(1/10 : ℝ)+(0 : ℝ) = (24 : ℝ)-(0 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → |x-(24 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check2 : claim2 := by
  unfold claim2
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim3 : Prop :=
  ∀ t z : ℝ, (0 : ℝ) ≤ t → t ≤ (0 : ℝ) → |z| ≤ (0 : ℝ) → |(0 : ℝ)+(0 : ℝ)*t+z-(24 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check3 : claim3 := by
  unfold claim3
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim4 : Prop :=
  (180 : ℝ)*(1/10 : ℝ)+(0 : ℝ) = (18 : ℝ)-(0 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → |x-(18 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check5 : claim5 := by
  unfold claim5
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim6 : Prop :=
  ∀ t z : ℝ, (1 : ℝ) ≤ t → t ≤ (1 : ℝ) → |z| ≤ (0 : ℝ) → |(0 : ℝ)+(0 : ℝ)*t+z-(18 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check6 : claim6 := by
  unfold claim6
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim7 : Prop :=
  (160 : ℝ)*(1/10 : ℝ)+(0 : ℝ) = (16 : ℝ)-(0 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → |x-(16 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check8 : claim8 := by
  unfold claim8
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim9 : Prop :=
  ∀ t z : ℝ, (2 : ℝ) ≤ t → t ≤ (2 : ℝ) → |z| ≤ (0 : ℝ) → |(0 : ℝ)+(0 : ℝ)*t+z-(16 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check9 : claim9 := by
  unfold claim9
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim10 : Prop :=
  (140 : ℝ)*(1/10 : ℝ)+(0 : ℝ) = (14 : ℝ)-(0 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → |x-(14 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check11 : claim11 := by
  unfold claim11
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim12 : Prop :=
  ∀ t z : ℝ, (3 : ℝ) ≤ t → t ≤ (3 : ℝ) → |z| ≤ (0 : ℝ) → |(0 : ℝ)+(0 : ℝ)*t+z-(14 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check12 : claim12 := by
  unfold claim12
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim13 : Prop :=
  (80 : ℝ)*(1/10 : ℝ)+(0 : ℝ) = (8 : ℝ)-(0 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → |x-(8 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check14 : claim14 := by
  unfold claim14
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim15 : Prop :=
  ∀ t z : ℝ, (4 : ℝ) ≤ t → t ≤ (4 : ℝ) → |z| ≤ (0 : ℝ) → |(0 : ℝ)+(0 : ℝ)*t+z-(8 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check15 : claim15 := by
  unfold claim15
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim16 : Prop :=
  (100 : ℝ)*(1/10 : ℝ)+(0 : ℝ) = (10 : ℝ)-(0 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → |x-(10 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check17 : claim17 := by
  unfold claim17
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim18 : Prop :=
  ∀ t z : ℝ, (5 : ℝ) ≤ t → t ≤ (5 : ℝ) → |z| ≤ (0 : ℝ) → |(0 : ℝ)+(0 : ℝ)*t+z-(10 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check18 : claim18 := by
  unfold claim18
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim19 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → |x-(8 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check19 : claim19 := by
  unfold claim19
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim20 : Prop :=
  ∀ t z : ℝ, (6 : ℝ) ≤ t → t ≤ (6 : ℝ) → |z| ≤ (0 : ℝ) → |(0 : ℝ)+(0 : ℝ)*t+z-(8 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check20 : claim20 := by
  unfold claim20
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim21 : Prop :=
  (60 : ℝ)*(1/10 : ℝ)+(0 : ℝ) = (6 : ℝ)-(0 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → |x-(6 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check22 : claim22 := by
  unfold claim22
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim23 : Prop :=
  ∀ t z : ℝ, (7 : ℝ) ≤ t → t ≤ (7 : ℝ) → |z| ≤ (0 : ℝ) → |(0 : ℝ)+(0 : ℝ)*t+z-(6 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check23 : claim23 := by
  unfold claim23
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim24 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → |x-(8 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check24 : claim24 := by
  unfold claim24
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim25 : Prop :=
  ∀ t z : ℝ, (8 : ℝ) ≤ t → t ≤ (8 : ℝ) → |z| ≤ (0 : ℝ) → |(0 : ℝ)+(0 : ℝ)*t+z-(8 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check25 : claim25 := by
  unfold claim25
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim26 : Prop :=
  ∀ x y d : ℝ, x ≤ (0 : ℝ) → (0 : ℝ) ≤ y → (119/5 : ℝ) ≤ x+d → y+d ≤ (31/5 : ℝ) → False

private theorem check26 : claim26 := by
  unfold claim26
  intro x y d a b c e
  exact HoldoutLaw.noShift a b c e (by norm_num)

def claim27 : Prop :=
  ∀ b : ℝ, (b ≤ (-88/35 : ℝ)) → ((-1/10 : ℝ) ≤ b) → False

private theorem check27 : claim27 := by
  unfold claim27
  intro b
  grind

def claim28 : Prop :=
  0 ≤ (4000000001/1000000000 : ℝ) ∧ (4 : ℝ)^2+(0 : ℝ)^2 ≤ (4000000001/1000000000 : ℝ)^2

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  (200 : ℝ)*(1/10 : ℝ)+(0 : ℝ) = (24 : ℝ)-(4 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  norm_num

def claim30 : Prop :=
  ∀ x : ℝ, (4 : ℝ) ≤ x ∧ x ≤ (4 : ℝ) → |x-(24 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check30 : claim30 := by
  unfold claim30
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim31 : Prop :=
  ∀ t z : ℝ, (0 : ℝ) ≤ t → t ≤ (0 : ℝ) → |z| ≤ (4000000001/1000000000 : ℝ) → |(0 : ℝ)+(0 : ℝ)*t+z-(24 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check31 : claim31 := by
  unfold claim31
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim32 : Prop :=
  (17999999999199/100000000000 : ℝ)*(1/10 : ℝ)+(0 : ℝ) = (18 : ℝ)-(801/1000000000000 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  norm_num

def claim33 : Prop :=
  ∀ x : ℝ, (-801/1000000000000 : ℝ) ≤ x ∧ x ≤ (801/1000000000000 : ℝ) → |x-(18 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check33 : claim33 := by
  unfold claim33
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim34 : Prop :=
  ∀ t z : ℝ, (1 : ℝ) ≤ t → t ≤ (1 : ℝ) → |z| ≤ (4000000001/1000000000 : ℝ) → |(0 : ℝ)+(0 : ℝ)*t+z-(18 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check34 : claim34 := by
  unfold claim34
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim35 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → |x-(16 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check35 : claim35 := by
  unfold claim35
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim36 : Prop :=
  ∀ t z : ℝ, (2 : ℝ) ≤ t → t ≤ (2 : ℝ) → |z| ≤ (4000000001/1000000000 : ℝ) → |(0 : ℝ)+(0 : ℝ)*t+z-(16 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check36 : claim36 := by
  unfold claim36
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim37 : Prop :=
  (13999999999199/100000000000 : ℝ)*(1/10 : ℝ)+(0 : ℝ) = (14 : ℝ)-(801/1000000000000 : ℝ)

private theorem check37 : claim37 := by
  unfold claim37
  norm_num

def claim38 : Prop :=
  ∀ x : ℝ, (-801/1000000000000 : ℝ) ≤ x ∧ x ≤ (801/1000000000000 : ℝ) → |x-(14 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check38 : claim38 := by
  unfold claim38
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim39 : Prop :=
  ∀ t z : ℝ, (3 : ℝ) ≤ t → t ≤ (3 : ℝ) → |z| ≤ (4000000001/1000000000 : ℝ) → |(0 : ℝ)+(0 : ℝ)*t+z-(14 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check39 : claim39 := by
  unfold claim39
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim40 : Prop :=
  (120 : ℝ)*(1/10 : ℝ)+(0 : ℝ) = (8 : ℝ)-(-4 : ℝ)

private theorem check40 : claim40 := by
  unfold claim40
  norm_num

def claim41 : Prop :=
  ∀ x : ℝ, (-4 : ℝ) ≤ x ∧ x ≤ (-4 : ℝ) → |x-(8 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check41 : claim41 := by
  unfold claim41
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim42 : Prop :=
  ∀ t z : ℝ, (4 : ℝ) ≤ t → t ≤ (4 : ℝ) → |z| ≤ (4000000001/1000000000 : ℝ) → |(0 : ℝ)+(0 : ℝ)*t+z-(8 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check42 : claim42 := by
  unfold claim42
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim43 : Prop :=
  (9999999999199/100000000000 : ℝ)*(1/10 : ℝ)+(0 : ℝ) = (10 : ℝ)-(801/1000000000000 : ℝ)

private theorem check43 : claim43 := by
  unfold claim43
  norm_num

def claim44 : Prop :=
  ∀ x : ℝ, (-801/1000000000000 : ℝ) ≤ x ∧ x ≤ (801/1000000000000 : ℝ) → |x-(10 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check44 : claim44 := by
  unfold claim44
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim45 : Prop :=
  ∀ t z : ℝ, (5 : ℝ) ≤ t → t ≤ (5 : ℝ) → |z| ≤ (4000000001/1000000000 : ℝ) → |(0 : ℝ)+(0 : ℝ)*t+z-(10 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check45 : claim45 := by
  unfold claim45
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim46 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → |x-(8 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check46 : claim46 := by
  unfold claim46
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim47 : Prop :=
  ∀ t z : ℝ, (6 : ℝ) ≤ t → t ≤ (6 : ℝ) → |z| ≤ (4000000001/1000000000 : ℝ) → |(0 : ℝ)+(0 : ℝ)*t+z-(8 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check47 : claim47 := by
  unfold claim47
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim48 : Prop :=
  (5999999999199/100000000000 : ℝ)*(1/10 : ℝ)+(0 : ℝ) = (6 : ℝ)-(801/1000000000000 : ℝ)

private theorem check48 : claim48 := by
  unfold claim48
  norm_num

def claim49 : Prop :=
  ∀ x : ℝ, (-801/1000000000000 : ℝ) ≤ x ∧ x ≤ (801/1000000000000 : ℝ) → |x-(6 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check49 : claim49 := by
  unfold claim49
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim50 : Prop :=
  ∀ t z : ℝ, (7 : ℝ) ≤ t → t ≤ (7 : ℝ) → |z| ≤ (4000000001/1000000000 : ℝ) → |(0 : ℝ)+(0 : ℝ)*t+z-(6 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check50 : claim50 := by
  unfold claim50
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim51 : Prop :=
  (40 : ℝ)*(1/10 : ℝ)+(0 : ℝ) = (8 : ℝ)-(4 : ℝ)

private theorem check51 : claim51 := by
  unfold claim51
  norm_num

def claim52 : Prop :=
  ∀ x : ℝ, (4 : ℝ) ≤ x ∧ x ≤ (4 : ℝ) → |x-(8 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check52 : claim52 := by
  unfold claim52
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim53 : Prop :=
  ∀ t z : ℝ, (8 : ℝ) ≤ t → t ≤ (8 : ℝ) → |z| ≤ (4000000001/1000000000 : ℝ) → |(0 : ℝ)+(0 : ℝ)*t+z-(8 : ℝ)| ≤ (2 : ℝ)*(1/10 : ℝ)+(0 : ℝ) → False

private theorem check53 : claim53 := by
  unfold claim53
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim54 : Prop :=
  ∀ x y d : ℝ, x ≤ (4 : ℝ) → (4 : ℝ) ≤ y → (119/5 : ℝ) ≤ x+d → y+d ≤ (41/5 : ℝ) → False

private theorem check54 : claim54 := by
  unfold claim54
  intro x y d a b c e
  exact HoldoutLaw.noShift a b c e (by norm_num)

def claim55 : Prop :=
  (99/5 : ℝ) ≤ (99/5 : ℝ) ∧ (99/5 : ℝ) ≤ (101/5 : ℝ)

private theorem check55 : claim55 := by
  unfold claim55
  norm_num

def claim56 : Prop :=
  (19750000000801/1000000000000 : ℝ) ≤ (99/5 : ℝ) ∧ (99/5 : ℝ) ≤ (20149999999199/1000000000000 : ℝ)

private theorem check56 : claim56 := by
  unfold claim56
  norm_num

def claim57 : Prop :=
  (197/10 : ℝ) ≤ (99/5 : ℝ) ∧ (99/5 : ℝ) ≤ (201/10 : ℝ)

private theorem check57 : claim57 := by
  unfold claim57
  norm_num

def claim58 : Prop :=
  (19650000000801/1000000000000 : ℝ) ≤ (99/5 : ℝ) ∧ (99/5 : ℝ) ≤ (20049999999199/1000000000000 : ℝ)

private theorem check58 : claim58 := by
  unfold claim58
  norm_num

def claim59 : Prop :=
  (98/5 : ℝ) ≤ (99/5 : ℝ) ∧ (99/5 : ℝ) ≤ (20 : ℝ)

private theorem check59 : claim59 := by
  unfold claim59
  norm_num

def claim60 : Prop :=
  (19550000000801/1000000000000 : ℝ) ≤ (99/5 : ℝ) ∧ (99/5 : ℝ) ≤ (19949999999199/1000000000000 : ℝ)

private theorem check60 : claim60 := by
  unfold claim60
  norm_num

def claim61 : Prop :=
  (39/2 : ℝ) ≤ (99/5 : ℝ) ∧ (99/5 : ℝ) ≤ (199/10 : ℝ)

private theorem check61 : claim61 := by
  unfold claim61
  norm_num

def claim62 : Prop :=
  (19450000000801/1000000000000 : ℝ) ≤ (99/5 : ℝ) ∧ (99/5 : ℝ) ≤ (19849999999199/1000000000000 : ℝ)

private theorem check62 : claim62 := by
  unfold claim62
  norm_num

def claim63 : Prop :=
  (97/5 : ℝ) ≤ (99/5 : ℝ) ∧ (99/5 : ℝ) ≤ (99/5 : ℝ)

private theorem check63 : claim63 := by
  unfold claim63
  norm_num

theorem constraints : ((((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ claim7))) ∧ (((claim8 ∧ claim9) ∧ (claim10 ∧ claim11)) ∧ ((claim12 ∧ claim13) ∧ (claim14 ∧ claim15)))) ∧ ((((claim16 ∧ claim17) ∧ (claim18 ∧ claim19)) ∧ ((claim20 ∧ claim21) ∧ (claim22 ∧ claim23))) ∧ (((claim24 ∧ claim25) ∧ (claim26 ∧ claim27)) ∧ ((claim28 ∧ claim29) ∧ (claim30 ∧ claim31))))) ∧ (((((claim32 ∧ claim33) ∧ (claim34 ∧ claim35)) ∧ ((claim36 ∧ claim37) ∧ (claim38 ∧ claim39))) ∧ (((claim40 ∧ claim41) ∧ (claim42 ∧ claim43)) ∧ ((claim44 ∧ claim45) ∧ (claim46 ∧ claim47)))) ∧ ((((claim48 ∧ claim49) ∧ (claim50 ∧ claim51)) ∧ ((claim52 ∧ claim53) ∧ (claim54 ∧ claim55))) ∧ (((claim56 ∧ claim57) ∧ (claim58 ∧ claim59)) ∧ ((claim60 ∧ claim61) ∧ (claim62 ∧ claim63)))))) :=
  ⟨⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, check7⟩⟩⟩, ⟨⟨⟨check8, check9⟩, ⟨check10, check11⟩⟩, ⟨⟨check12, check13⟩, ⟨check14, check15⟩⟩⟩⟩, ⟨⟨⟨⟨check16, check17⟩, ⟨check18, check19⟩⟩, ⟨⟨check20, check21⟩, ⟨check22, check23⟩⟩⟩, ⟨⟨⟨check24, check25⟩, ⟨check26, check27⟩⟩, ⟨⟨check28, check29⟩, ⟨check30, check31⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check32, check33⟩, ⟨check34, check35⟩⟩, ⟨⟨check36, check37⟩, ⟨check38, check39⟩⟩⟩, ⟨⟨⟨check40, check41⟩, ⟨check42, check43⟩⟩, ⟨⟨check44, check45⟩, ⟨check46, check47⟩⟩⟩⟩, ⟨⟨⟨⟨check48, check49⟩, ⟨check50, check51⟩⟩, ⟨⟨check52, check53⟩, ⟨check54, check55⟩⟩⟩, ⟨⟨⟨check56, check57⟩, ⟨check58, check59⟩⟩, ⟨⟨check60, check61⟩, ⟨check62, check63⟩⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms HoldoutLaw.chord
#print axioms HoldoutLaw.box
#print axioms HoldoutLaw.hit
#print axioms HoldoutLaw.miss
#print axioms HoldoutLaw.noShift
#print axioms HoldoutLaw.adjustment
#print axioms HoldoutLaw.inside
#print axioms HoldoutLaw.reciprocal
#print axioms HoldoutLaw.projection
#print axioms HoldoutLaw.product
#print axioms HoldoutLaw.forbidden
