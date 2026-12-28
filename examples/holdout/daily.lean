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
  (553233665566250/179324110243729 : ℝ)*(51512879/1000000 : ℝ)+(1/2000 : ℝ) = (9750190523727/13924604000 : ℝ)-(54129/100 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  ∀ x : ℝ, (9750190523727/13924604000 : ℝ) ≤ x ∧ x ≤ (9751548248029/13924604000 : ℝ) → |x-(54129/100 : ℝ)| ≤ (2 : ℝ)*(51512879/1000000 : ℝ)+(1/2000 : ℝ) → False

private theorem check2 : claim2 := by
  unfold claim2
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim3 : Prop :=
  ∀ t z : ℝ, (1629 : ℝ) ≤ t → t ≤ (1630 : ℝ) → |z| ≤ (0 : ℝ) → |(7538457635769/13924604000 : ℝ)+(612139/6278000 : ℝ)*t+z-(54129/100 : ℝ)| ≤ (2 : ℝ)*(51512879/1000000 : ℝ)+(1/2000 : ℝ) → False

private theorem check3 : claim3 := by
  unfold claim3
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim4 : Prop :=
  (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (112923299/500000 : ℝ) ≤ x+d ∧ x+d ≤ (350515701/500000 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim6 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (36124137/125000 : ℝ) ≤ x+d ∧ x+d ≤ (85412113/125000 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim7 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (4659671/25000 : ℝ) ≤ x+d ∧ x+d ≤ (16293879/25000 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim8 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (177621751/500000 : ℝ) ≤ x+d ∧ x+d ≤ (377387249/500000 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim9 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (155878889/500000 : ℝ) ≤ x+d ∧ x+d ≤ (320178111/500000 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim10 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (116312527/500000 : ℝ) ≤ x+d ∧ x+d ≤ (369525473/500000 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim11 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (9399423/50000 : ℝ) ≤ x+d ∧ x+d ≤ (32373677/50000 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim12 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (-1345543/2500 : ℝ) ≤ x+d ∧ x+d ≤ (719067/625 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim13 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (109093839/250000 : ℝ) ≤ x+d ∧ x+d ≤ (214659161/250000 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim14 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (163715239/500000 : ℝ) ≤ x+d ∧ x+d ≤ (356348761/500000 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim15 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (5761084/15625 : ℝ) ≤ x+d ∧ x+d ≤ (24547457/31250 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim16 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (176998633/500000 : ℝ) ≤ x+d ∧ x+d ≤ (344256367/500000 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim17 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (40654443/100000 : ℝ) ≤ x+d ∧ x+d ≤ (76351557/100000 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim18 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (176901307/500000 : ℝ) ≤ x+d ∧ x+d ≤ (344469693/500000 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim19 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (2311159/100000 : ℝ) ≤ x+d ∧ x+d ≤ (96526841/100000 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim20 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (81557783/250000 : ℝ) ≤ x+d ∧ x+d ≤ (174945717/250000 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim21 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (972091/2500 : ℝ) ≤ x+d ∧ x+d ≤ (1982469/2500 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim22 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (175698277/500000 : ℝ) ≤ x+d ∧ x+d ≤ (366430723/500000 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim23 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (187753821/500000 : ℝ) ≤ x+d ∧ x+d ≤ (364230179/500000 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim24 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (66554853/250000 : ℝ) ≤ x+d ∧ x+d ≤ (173988647/250000 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim25 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (7931358/15625 : ℝ) ≤ x+d ∧ x+d ≤ (46679693/62500 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim26 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (7504607/15625 : ℝ) ≤ x+d ∧ x+d ≤ (21837911/31250 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim27 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (77807163/500000 : ℝ) ≤ x+d ∧ x+d ≤ (446669837/500000 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim28 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (22572983/50000 : ℝ) ≤ x+d ∧ x+d ≤ (36339517/50000 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim29 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (224322197/500000 : ℝ) ≤ x+d ∧ x+d ≤ (324819803/500000 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim30 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (60736577/125000 : ℝ) ≤ x+d ∧ x+d ≤ (85609673/125000 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim31 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (48351783/100000 : ℝ) ≤ x+d ∧ x+d ≤ (68472817/100000 : ℝ)

private theorem check31 : claim31 := by
  unfold claim31
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim32 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (230770951/500000 : ℝ) ≤ x+d ∧ x+d ≤ (334400049/500000 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim33 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (5654589/12500 : ℝ) ≤ x+d ∧ x+d ≤ (8182461/12500 : ℝ)

private theorem check33 : claim33 := by
  unfold claim33
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim34 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (45478649/100000 : ℝ) ≤ x+d ∧ x+d ≤ (68364551/100000 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim35 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (220074103/500000 : ℝ) ≤ x+d ∧ x+d ≤ (327213897/500000 : ℝ)

private theorem check35 : claim35 := by
  unfold claim35
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim36 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (107248431/250000 : ℝ) ≤ x+d ∧ x+d ≤ (166791569/250000 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim37 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (116564931/250000 : ℝ) ≤ x+d ∧ x+d ≤ (168301569/250000 : ℝ)

private theorem check37 : claim37 := by
  unfold claim37
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim38 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (219131871/500000 : ℝ) ≤ x+d ∧ x+d ≤ (322158129/500000 : ℝ)

private theorem check38 : claim38 := by
  unfold claim38
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim39 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (105525643/250000 : ℝ) ≤ x+d ∧ x+d ≤ (184951357/250000 : ℝ)

private theorem check39 : claim39 := by
  unfold claim39
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim40 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (101472891/250000 : ℝ) ≤ x+d ∧ x+d ≤ (174939109/250000 : ℝ)

private theorem check40 : claim40 := by
  unfold claim40
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim41 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (187543129/500000 : ℝ) ≤ x+d ∧ x+d ≤ (337221871/500000 : ℝ)

private theorem check41 : claim41 := by
  unfold claim41
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim42 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (208348307/500000 : ℝ) ≤ x+d ∧ x+d ≤ (332193693/500000 : ℝ)

private theorem check42 : claim42 := by
  unfold claim42
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim43 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (20750027/50000 : ℝ) ≤ x+d ∧ x+d ≤ (33172273/50000 : ℝ)

private theorem check43 : claim43 := by
  unfold claim43
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim44 : Prop :=
  (112923299/500000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (350515701/500000 : ℝ)

private theorem check44 : claim44 := by
  unfold claim44
  norm_num

def claim45 : Prop :=
  (36124137/125000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (85412113/125000 : ℝ)

private theorem check45 : claim45 := by
  unfold claim45
  norm_num

def claim46 : Prop :=
  (4659671/25000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (16293879/25000 : ℝ)

private theorem check46 : claim46 := by
  unfold claim46
  norm_num

def claim47 : Prop :=
  (177621751/500000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (377387249/500000 : ℝ)

private theorem check47 : claim47 := by
  unfold claim47
  norm_num

def claim48 : Prop :=
  (155878889/500000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (320178111/500000 : ℝ)

private theorem check48 : claim48 := by
  unfold claim48
  norm_num

def claim49 : Prop :=
  (116312527/500000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (369525473/500000 : ℝ)

private theorem check49 : claim49 := by
  unfold claim49
  norm_num

def claim50 : Prop :=
  (9399423/50000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (32373677/50000 : ℝ)

private theorem check50 : claim50 := by
  unfold claim50
  norm_num

def claim51 : Prop :=
  (-1345543/2500 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (719067/625 : ℝ)

private theorem check51 : claim51 := by
  unfold claim51
  norm_num

def claim52 : Prop :=
  (109093839/250000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (214659161/250000 : ℝ)

private theorem check52 : claim52 := by
  unfold claim52
  norm_num

def claim53 : Prop :=
  (163715239/500000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (356348761/500000 : ℝ)

private theorem check53 : claim53 := by
  unfold claim53
  norm_num

def claim54 : Prop :=
  (5761084/15625 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (24547457/31250 : ℝ)

private theorem check54 : claim54 := by
  unfold claim54
  norm_num

def claim55 : Prop :=
  (176998633/500000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (344256367/500000 : ℝ)

private theorem check55 : claim55 := by
  unfold claim55
  norm_num

def claim56 : Prop :=
  (40654443/100000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (76351557/100000 : ℝ)

private theorem check56 : claim56 := by
  unfold claim56
  norm_num

def claim57 : Prop :=
  (176901307/500000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (344469693/500000 : ℝ)

private theorem check57 : claim57 := by
  unfold claim57
  norm_num

def claim58 : Prop :=
  (2311159/100000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (96526841/100000 : ℝ)

private theorem check58 : claim58 := by
  unfold claim58
  norm_num

def claim59 : Prop :=
  (81557783/250000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (174945717/250000 : ℝ)

private theorem check59 : claim59 := by
  unfold claim59
  norm_num

def claim60 : Prop :=
  (972091/2500 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (1982469/2500 : ℝ)

private theorem check60 : claim60 := by
  unfold claim60
  norm_num

def claim61 : Prop :=
  (175698277/500000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (366430723/500000 : ℝ)

private theorem check61 : claim61 := by
  unfold claim61
  norm_num

def claim62 : Prop :=
  (187753821/500000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (364230179/500000 : ℝ)

private theorem check62 : claim62 := by
  unfold claim62
  norm_num

def claim63 : Prop :=
  (66554853/250000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (173988647/250000 : ℝ)

private theorem check63 : claim63 := by
  unfold claim63
  norm_num

def claim64 : Prop :=
  (7931358/15625 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (46679693/62500 : ℝ)

private theorem check64 : claim64 := by
  unfold claim64
  norm_num

def claim65 : Prop :=
  (7504607/15625 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (21837911/31250 : ℝ)

private theorem check65 : claim65 := by
  unfold claim65
  norm_num

def claim66 : Prop :=
  (77807163/500000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (446669837/500000 : ℝ)

private theorem check66 : claim66 := by
  unfold claim66
  norm_num

def claim67 : Prop :=
  (22572983/50000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (36339517/50000 : ℝ)

private theorem check67 : claim67 := by
  unfold claim67
  norm_num

def claim68 : Prop :=
  (224322197/500000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (324819803/500000 : ℝ)

private theorem check68 : claim68 := by
  unfold claim68
  norm_num

def claim69 : Prop :=
  (60736577/125000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (85609673/125000 : ℝ)

private theorem check69 : claim69 := by
  unfold claim69
  norm_num

def claim70 : Prop :=
  (48351783/100000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (68472817/100000 : ℝ)

private theorem check70 : claim70 := by
  unfold claim70
  norm_num

def claim71 : Prop :=
  (230770951/500000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (334400049/500000 : ℝ)

private theorem check71 : claim71 := by
  unfold claim71
  norm_num

def claim72 : Prop :=
  (5654589/12500 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (8182461/12500 : ℝ)

private theorem check72 : claim72 := by
  unfold claim72
  norm_num

def claim73 : Prop :=
  (45478649/100000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (68364551/100000 : ℝ)

private theorem check73 : claim73 := by
  unfold claim73
  norm_num

def claim74 : Prop :=
  (220074103/500000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (327213897/500000 : ℝ)

private theorem check74 : claim74 := by
  unfold claim74
  norm_num

def claim75 : Prop :=
  (107248431/250000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (166791569/250000 : ℝ)

private theorem check75 : claim75 := by
  unfold claim75
  norm_num

def claim76 : Prop :=
  (116564931/250000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (168301569/250000 : ℝ)

private theorem check76 : claim76 := by
  unfold claim76
  norm_num

def claim77 : Prop :=
  (219131871/500000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (322158129/500000 : ℝ)

private theorem check77 : claim77 := by
  unfold claim77
  norm_num

def claim78 : Prop :=
  (105525643/250000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (184951357/250000 : ℝ)

private theorem check78 : claim78 := by
  unfold claim78
  norm_num

def claim79 : Prop :=
  (101472891/250000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (174939109/250000 : ℝ)

private theorem check79 : claim79 := by
  unfold claim79
  norm_num

def claim80 : Prop :=
  (187543129/500000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (337221871/500000 : ℝ)

private theorem check80 : claim80 := by
  unfold claim80
  norm_num

def claim81 : Prop :=
  (208348307/500000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (332193693/500000 : ℝ)

private theorem check81 : claim81 := by
  unfold claim81
  norm_num

def claim82 : Prop :=
  (20750027/50000 : ℝ) ≤ (573981567/1000000 : ℝ) ∧ (573981567/1000000 : ℝ) ≤ (33172273/50000 : ℝ)

private theorem check82 : claim82 := by
  unfold claim82
  norm_num

def claim83 : Prop :=
  (699322228357750/210107475987099 : ℝ)*(60355749/1000000 : ℝ)+(1/2000 : ℝ) = (9773271836861/13924604000 : ℝ)-(250491/500 : ℝ)

private theorem check83 : claim83 := by
  unfold claim83
  norm_num

def claim84 : Prop :=
  ∀ x : ℝ, (9773271836861/13924604000 : ℝ) ≤ x ∧ x ≤ (9774629561163/13924604000 : ℝ) → |x-(250491/500 : ℝ)| ≤ (2 : ℝ)*(60355749/1000000 : ℝ)+(1/2000 : ℝ) → False

private theorem check84 : claim84 := by
  unfold claim84
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim85 : Prop :=
  ∀ t z : ℝ, (1646 : ℝ) ≤ t → t ≤ (1647 : ℝ) → |z| ≤ (0 : ℝ) → |(7538457635769/13924604000 : ℝ)+(612139/6278000 : ℝ)*t+z-(250491/500 : ℝ)| ≤ (2 : ℝ)*(60355749/1000000 : ℝ)+(1/2000 : ℝ) → False

private theorem check85 : claim85 := by
  unfold claim85
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim86 : Prop :=
  (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)

private theorem check86 : claim86 := by
  unfold claim86
  norm_num

def claim87 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (440790489/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (690819511/1000000 : ℝ)

private theorem check87 : claim87 := by
  unfold claim87
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim88 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (101612387/200000 : ℝ) ≤ x+d ∧ x+d ≤ (133135213/200000 : ℝ)

private theorem check88 : claim88 := by
  unfold claim88
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim89 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (259330119/500000 : ℝ) ≤ x+d ∧ x+d ≤ (309903881/500000 : ℝ)

private theorem check89 : claim89 := by
  unfold claim89
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim90 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (132894241/250000 : ℝ) ≤ x+d ∧ x+d ≤ (156013259/250000 : ℝ)

private theorem check90 : claim90 := by
  unfold claim90
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim91 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (498293597/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (601092403/1000000 : ℝ)

private theorem check91 : claim91 := by
  unfold claim91
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim92 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (132540339/250000 : ℝ) ≤ x+d ∧ x+d ≤ (156950661/250000 : ℝ)

private theorem check92 : claim92 := by
  unfold claim92
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim93 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (235842633/500000 : ℝ) ≤ x+d ∧ x+d ≤ (344211367/500000 : ℝ)

private theorem check93 : claim93 := by
  unfold claim93
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim94 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (129526031/250000 : ℝ) ≤ x+d ∧ x+d ≤ (161847469/250000 : ℝ)

private theorem check94 : claim94 := by
  unfold claim94
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim95 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (528723509/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (633370491/1000000 : ℝ)

private theorem check95 : claim95 := by
  unfold claim95
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim96 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (260433329/500000 : ℝ) ≤ x+d ∧ x+d ≤ (308968671/500000 : ℝ)

private theorem check96 : claim96 := by
  unfold claim96
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim97 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (525095589/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (618472411/1000000 : ℝ)

private theorem check97 : claim97 := by
  unfold claim97
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim98 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (470116377/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (611041623/1000000 : ℝ)

private theorem check98 : claim98 := by
  unfold claim98
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim99 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (7541379/15625 : ℝ) ≤ x+d ∧ x+d ≤ (9485996/15625 : ℝ)

private theorem check99 : claim99 := by
  unfold claim99
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim100 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (252087397/500000 : ℝ) ≤ x+d ∧ x+d ≤ (309997603/500000 : ℝ)

private theorem check100 : claim100 := by
  unfold claim100
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim101 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (256067287/500000 : ℝ) ≤ x+d ∧ x+d ≤ (306183713/500000 : ℝ)

private theorem check101 : claim101 := by
  unfold claim101
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim102 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (521503769/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (625904231/1000000 : ℝ)

private theorem check102 : claim102 := by
  unfold claim102
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim103 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (9689067/200000 : ℝ) ≤ x+d ∧ x+d ≤ (193375733/200000 : ℝ)

private theorem check103 : claim103 := by
  unfold claim103
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim104 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (23340981/50000 : ℝ) ≤ x+d ∧ x+d ≤ (31646419/50000 : ℝ)

private theorem check104 : claim104 := by
  unfold claim104
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim105 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (62505683/125000 : ℝ) ≤ x+d ∧ x+d ≤ (75017567/125000 : ℝ)

private theorem check105 : claim105 := by
  unfold claim105
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim106 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (497318279/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (600501721/1000000 : ℝ)

private theorem check106 : claim106 := by
  unfold claim106
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim107 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (381995423/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (697476577/1000000 : ℝ)

private theorem check107 : claim107 := by
  unfold claim107
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim108 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (241139487/500000 : ℝ) ≤ x+d ∧ x+d ≤ (298243513/500000 : ℝ)

private theorem check108 : claim108 := by
  unfold claim108
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim109 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (426156331/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (554415669/1000000 : ℝ)

private theorem check109 : claim109 := by
  unfold claim109
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim110 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (440625751/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (561338249/1000000 : ℝ)

private theorem check110 : claim110 := by
  unfold claim110
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim111 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (17451579/50000 : ℝ) ≤ x+d ∧ x+d ≤ (35442621/50000 : ℝ)

private theorem check111 : claim111 := by
  unfold claim111
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim112 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (454265231/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (820286769/1000000 : ℝ)

private theorem check112 : claim112 := by
  unfold claim112
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim113 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (521136637/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (659235363/1000000 : ℝ)

private theorem check113 : claim113 := by
  unfold claim113
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim114 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (102207167/200000 : ℝ) ≤ x+d ∧ x+d ≤ (122704433/200000 : ℝ)

private theorem check114 : claim114 := by
  unfold claim114
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim115 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (104313893/200000 : ℝ) ≤ x+d ∧ x+d ≤ (122608107/200000 : ℝ)

private theorem check115 : claim115 := by
  unfold claim115
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim116 : Prop :=
  (157888239/500000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (407916761/500000 : ℝ)

private theorem check116 : claim116 := by
  unfold claim116
  norm_num

def claim117 : Prop :=
  (42925537/100000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (74448263/100000 : ℝ)

private theorem check117 : claim117 := by
  unfold claim117
  norm_num

def claim118 : Prop :=
  (7313859/15625 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (20949407/31250 : ℝ)

private theorem check118 : claim118 := by
  unfold claim118
  norm_num

def claim119 : Prop :=
  (121334857/250000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (167572643/250000 : ℝ)

private theorem check119 : claim119 := by
  unfold claim119
  norm_num

def claim120 : Prop :=
  (223447347/500000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (326245653/500000 : ℝ)

private theorem check120 : claim120 := by
  unfold claim120
  norm_num

def claim121 : Prop :=
  (120335303/250000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (169155697/250000 : ℝ)

private theorem check121 : claim121 := by
  unfold claim121
  norm_num

def claim122 : Prop :=
  (45414629/125000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (99598871/125000 : ℝ)

private theorem check122 : claim122 := by
  unfold claim122
  norm_num

def claim123 : Prop :=
  (113365437/250000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (178008063/250000 : ℝ)

private theorem check123 : claim123 := by
  unfold claim123
  norm_num

def claim124 : Prop :=
  (238200259/500000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (342846741/500000 : ℝ)

private theorem check124 : claim124 := by
  unfold claim124
  norm_num

def claim125 : Prop :=
  (59041477/125000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (83309023/125000 : ℝ)

private theorem check125 : claim125 := by
  unfold claim125
  norm_num

def claim126 : Prop :=
  (239203839/500000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (332580161/500000 : ℝ)

private theorem check126 : claim126 := by
  unfold claim126
  norm_num

def claim127 : Prop :=
  (199827127/500000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (340751873/500000 : ℝ)

private theorem check127 : claim127 := by
  unfold claim127
  norm_num

def claim128 : Prop :=
  (105105253/250000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (167332747/250000 : ℝ)

private theorem check128 : claim128 := by
  unfold claim128
  norm_num

def claim129 : Prop :=
  (6972892/15625 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (42369057/62500 : ℝ)

private theorem check129 : claim129 := by
  unfold claim129
  norm_num

def claim130 : Prop :=
  (57752331/125000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (82810419/125000 : ℝ)

private theorem check130 : claim130 := by
  unfold claim130
  norm_num

def claim131 : Prop :=
  (234652019/500000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (339051981/500000 : ℝ)

private theorem check131 : claim131 := by
  unfold claim131
  norm_num

def claim132 : Prop :=
  (-41077083/100000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (142609483/100000 : ℝ)

private theorem check132 : claim132 := by
  unfold claim132
  norm_num

def claim133 : Prop :=
  (19188287/50000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (35799113/50000 : ℝ)

private theorem check133 : claim133 := by
  unfold claim133
  norm_num

def claim134 : Prop :=
  (112499607/250000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (162546893/250000 : ℝ)

private theorem check134 : claim134 := by
  unfold claim134
  norm_num

def claim135 : Prop :=
  (222863529/500000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (326046471/500000 : ℝ)

private theorem check135 : claim135 := by
  unfold claim135
  norm_num

def claim136 : Prop :=
  (112127673/500000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (427608327/500000 : ℝ)

private theorem check136 : claim136 := by
  unfold claim136
  norm_num

def claim137 : Prop :=
  (53146931/125000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (81698819/125000 : ℝ)

private theorem check137 : claim137 := by
  unfold claim137
  norm_num

def claim138 : Prop :=
  (181013581/500000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (309272419/500000 : ℝ)

private theorem check138 : claim138 := by
  unfold claim138
  norm_num

def claim139 : Prop :=
  (190135001/500000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (310846999/500000 : ℝ)

private theorem check139 : claim139 := by
  unfold claim139
  norm_num

def claim140 : Prop :=
  (8456083/50000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (44438117/50000 : ℝ)

private theorem check140 : claim140 := by
  unfold claim140
  norm_num

def claim141 : Prop :=
  (135627481/500000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (501648519/500000 : ℝ)

private theorem check141 : claim141 := by
  unfold claim141
  norm_num

def claim142 : Prop :=
  (226043887/500000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (364142113/500000 : ℝ)

private theorem check142 : claim142 := by
  unfold claim142
  norm_num

def claim143 : Prop :=
  (45979317/100000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (66476483/100000 : ℝ)

private theorem check143 : claim143 := by
  unfold claim143
  norm_num

def claim144 : Prop :=
  (47583443/100000 : ℝ) ≤ (551942133/1000000 : ℝ) ∧ (551942133/1000000 : ℝ) ≤ (65877557/100000 : ℝ)

private theorem check144 : claim144 := by
  unfold claim144
  norm_num

def claim145 : Prop :=
  (2254867132750/1543363010391 : ℝ)*(29908397/500000 : ℝ)+(1/2000 : ℝ) = (627241/1000 : ℝ)-(3482219657/6450375 : ℝ)

private theorem check145 : claim145 := by
  unfold claim145
  norm_num

def claim146 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (112923299/500000 : ℝ) ≤ x+d ∧ x+d ≤ (350515701/500000 : ℝ)

private theorem check146 : claim146 := by
  unfold claim146
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim147 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (36124137/125000 : ℝ) ≤ x+d ∧ x+d ≤ (85412113/125000 : ℝ)

private theorem check147 : claim147 := by
  unfold claim147
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim148 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (4659671/25000 : ℝ) ≤ x+d ∧ x+d ≤ (16293879/25000 : ℝ)

private theorem check148 : claim148 := by
  unfold claim148
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim149 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (177621751/500000 : ℝ) ≤ x+d ∧ x+d ≤ (377387249/500000 : ℝ)

private theorem check149 : claim149 := by
  unfold claim149
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim150 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (155878889/500000 : ℝ) ≤ x+d ∧ x+d ≤ (320178111/500000 : ℝ)

private theorem check150 : claim150 := by
  unfold claim150
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim151 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (116312527/500000 : ℝ) ≤ x+d ∧ x+d ≤ (369525473/500000 : ℝ)

private theorem check151 : claim151 := by
  unfold claim151
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim152 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (9399423/50000 : ℝ) ≤ x+d ∧ x+d ≤ (32373677/50000 : ℝ)

private theorem check152 : claim152 := by
  unfold claim152
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim153 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (-1345543/2500 : ℝ) ≤ x+d ∧ x+d ≤ (719067/625 : ℝ)

private theorem check153 : claim153 := by
  unfold claim153
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim154 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (109093839/250000 : ℝ) ≤ x+d ∧ x+d ≤ (214659161/250000 : ℝ)

private theorem check154 : claim154 := by
  unfold claim154
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim155 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (163715239/500000 : ℝ) ≤ x+d ∧ x+d ≤ (356348761/500000 : ℝ)

private theorem check155 : claim155 := by
  unfold claim155
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim156 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (5761084/15625 : ℝ) ≤ x+d ∧ x+d ≤ (24547457/31250 : ℝ)

private theorem check156 : claim156 := by
  unfold claim156
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim157 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (176998633/500000 : ℝ) ≤ x+d ∧ x+d ≤ (344256367/500000 : ℝ)

private theorem check157 : claim157 := by
  unfold claim157
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim158 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (40654443/100000 : ℝ) ≤ x+d ∧ x+d ≤ (76351557/100000 : ℝ)

private theorem check158 : claim158 := by
  unfold claim158
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim159 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (176901307/500000 : ℝ) ≤ x+d ∧ x+d ≤ (344469693/500000 : ℝ)

private theorem check159 : claim159 := by
  unfold claim159
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim160 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (2311159/100000 : ℝ) ≤ x+d ∧ x+d ≤ (96526841/100000 : ℝ)

private theorem check160 : claim160 := by
  unfold claim160
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim161 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (81557783/250000 : ℝ) ≤ x+d ∧ x+d ≤ (174945717/250000 : ℝ)

private theorem check161 : claim161 := by
  unfold claim161
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim162 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (972091/2500 : ℝ) ≤ x+d ∧ x+d ≤ (1982469/2500 : ℝ)

private theorem check162 : claim162 := by
  unfold claim162
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim163 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (175698277/500000 : ℝ) ≤ x+d ∧ x+d ≤ (366430723/500000 : ℝ)

private theorem check163 : claim163 := by
  unfold claim163
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim164 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (187753821/500000 : ℝ) ≤ x+d ∧ x+d ≤ (364230179/500000 : ℝ)

private theorem check164 : claim164 := by
  unfold claim164
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim165 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (66554853/250000 : ℝ) ≤ x+d ∧ x+d ≤ (173988647/250000 : ℝ)

private theorem check165 : claim165 := by
  unfold claim165
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim166 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (7931358/15625 : ℝ) ≤ x+d ∧ x+d ≤ (46679693/62500 : ℝ)

private theorem check166 : claim166 := by
  unfold claim166
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim167 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (7504607/15625 : ℝ) ≤ x+d ∧ x+d ≤ (21837911/31250 : ℝ)

private theorem check167 : claim167 := by
  unfold claim167
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim168 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (77807163/500000 : ℝ) ≤ x+d ∧ x+d ≤ (446669837/500000 : ℝ)

private theorem check168 : claim168 := by
  unfold claim168
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim169 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (22572983/50000 : ℝ) ≤ x+d ∧ x+d ≤ (36339517/50000 : ℝ)

private theorem check169 : claim169 := by
  unfold claim169
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim170 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (224322197/500000 : ℝ) ≤ x+d ∧ x+d ≤ (324819803/500000 : ℝ)

private theorem check170 : claim170 := by
  unfold claim170
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim171 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (60736577/125000 : ℝ) ≤ x+d ∧ x+d ≤ (85609673/125000 : ℝ)

private theorem check171 : claim171 := by
  unfold claim171
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim172 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (48351783/100000 : ℝ) ≤ x+d ∧ x+d ≤ (68472817/100000 : ℝ)

private theorem check172 : claim172 := by
  unfold claim172
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim173 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (230770951/500000 : ℝ) ≤ x+d ∧ x+d ≤ (334400049/500000 : ℝ)

private theorem check173 : claim173 := by
  unfold claim173
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim174 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (5654589/12500 : ℝ) ≤ x+d ∧ x+d ≤ (8182461/12500 : ℝ)

private theorem check174 : claim174 := by
  unfold claim174
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim175 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (45478649/100000 : ℝ) ≤ x+d ∧ x+d ≤ (68364551/100000 : ℝ)

private theorem check175 : claim175 := by
  unfold claim175
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim176 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (220074103/500000 : ℝ) ≤ x+d ∧ x+d ≤ (327213897/500000 : ℝ)

private theorem check176 : claim176 := by
  unfold claim176
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim177 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (107248431/250000 : ℝ) ≤ x+d ∧ x+d ≤ (166791569/250000 : ℝ)

private theorem check177 : claim177 := by
  unfold claim177
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim178 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (116564931/250000 : ℝ) ≤ x+d ∧ x+d ≤ (168301569/250000 : ℝ)

private theorem check178 : claim178 := by
  unfold claim178
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim179 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (219131871/500000 : ℝ) ≤ x+d ∧ x+d ≤ (322158129/500000 : ℝ)

private theorem check179 : claim179 := by
  unfold claim179
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim180 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (105525643/250000 : ℝ) ≤ x+d ∧ x+d ≤ (184951357/250000 : ℝ)

private theorem check180 : claim180 := by
  unfold claim180
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim181 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (101472891/250000 : ℝ) ≤ x+d ∧ x+d ≤ (174939109/250000 : ℝ)

private theorem check181 : claim181 := by
  unfold claim181
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim182 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (187543129/500000 : ℝ) ≤ x+d ∧ x+d ≤ (337221871/500000 : ℝ)

private theorem check182 : claim182 := by
  unfold claim182
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim183 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (208348307/500000 : ℝ) ≤ x+d ∧ x+d ≤ (332193693/500000 : ℝ)

private theorem check183 : claim183 := by
  unfold claim183
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim184 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (7931358/15625 : ℝ) ≤ d → d ≤ (320178111/500000 : ℝ) → (20750027/50000 : ℝ) ≤ x+d ∧ x+d ≤ (33172273/50000 : ℝ)

private theorem check184 : claim184 := by
  unfold claim184
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (7931358/15625 : ℝ) ≤ (320178111/500000 : ℝ)) (by norm_num)

def claim185 : Prop :=
  (489801096875/596498892552 : ℝ)*(1444923/31250 : ℝ)+(1/2000 : ℝ) = (115563/200 : ℝ)-(3482219657/6450375 : ℝ)

private theorem check185 : claim185 := by
  unfold claim185
  norm_num

def claim186 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (440790489/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (690819511/1000000 : ℝ)

private theorem check186 : claim186 := by
  unfold claim186
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim187 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (101612387/200000 : ℝ) ≤ x+d ∧ x+d ≤ (133135213/200000 : ℝ)

private theorem check187 : claim187 := by
  unfold claim187
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim188 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (259330119/500000 : ℝ) ≤ x+d ∧ x+d ≤ (309903881/500000 : ℝ)

private theorem check188 : claim188 := by
  unfold claim188
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim189 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (132894241/250000 : ℝ) ≤ x+d ∧ x+d ≤ (156013259/250000 : ℝ)

private theorem check189 : claim189 := by
  unfold claim189
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim190 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (498293597/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (601092403/1000000 : ℝ)

private theorem check190 : claim190 := by
  unfold claim190
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim191 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (132540339/250000 : ℝ) ≤ x+d ∧ x+d ≤ (156950661/250000 : ℝ)

private theorem check191 : claim191 := by
  unfold claim191
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim192 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (235842633/500000 : ℝ) ≤ x+d ∧ x+d ≤ (344211367/500000 : ℝ)

private theorem check192 : claim192 := by
  unfold claim192
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim193 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (129526031/250000 : ℝ) ≤ x+d ∧ x+d ≤ (161847469/250000 : ℝ)

private theorem check193 : claim193 := by
  unfold claim193
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim194 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (528723509/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (633370491/1000000 : ℝ)

private theorem check194 : claim194 := by
  unfold claim194
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim195 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (260433329/500000 : ℝ) ≤ x+d ∧ x+d ≤ (308968671/500000 : ℝ)

private theorem check195 : claim195 := by
  unfold claim195
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim196 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (525095589/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (618472411/1000000 : ℝ)

private theorem check196 : claim196 := by
  unfold claim196
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim197 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (470116377/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (611041623/1000000 : ℝ)

private theorem check197 : claim197 := by
  unfold claim197
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim198 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (7541379/15625 : ℝ) ≤ x+d ∧ x+d ≤ (9485996/15625 : ℝ)

private theorem check198 : claim198 := by
  unfold claim198
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim199 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (252087397/500000 : ℝ) ≤ x+d ∧ x+d ≤ (309997603/500000 : ℝ)

private theorem check199 : claim199 := by
  unfold claim199
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim200 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (256067287/500000 : ℝ) ≤ x+d ∧ x+d ≤ (306183713/500000 : ℝ)

private theorem check200 : claim200 := by
  unfold claim200
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim201 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (521503769/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (625904231/1000000 : ℝ)

private theorem check201 : claim201 := by
  unfold claim201
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim202 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (9689067/200000 : ℝ) ≤ x+d ∧ x+d ≤ (193375733/200000 : ℝ)

private theorem check202 : claim202 := by
  unfold claim202
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim203 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (23340981/50000 : ℝ) ≤ x+d ∧ x+d ≤ (31646419/50000 : ℝ)

private theorem check203 : claim203 := by
  unfold claim203
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim204 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (62505683/125000 : ℝ) ≤ x+d ∧ x+d ≤ (75017567/125000 : ℝ)

private theorem check204 : claim204 := by
  unfold claim204
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim205 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (497318279/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (600501721/1000000 : ℝ)

private theorem check205 : claim205 := by
  unfold claim205
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim206 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (381995423/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (697476577/1000000 : ℝ)

private theorem check206 : claim206 := by
  unfold claim206
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim207 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (241139487/500000 : ℝ) ≤ x+d ∧ x+d ≤ (298243513/500000 : ℝ)

private theorem check207 : claim207 := by
  unfold claim207
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim208 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (426156331/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (554415669/1000000 : ℝ)

private theorem check208 : claim208 := by
  unfold claim208
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim209 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (440625751/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (561338249/1000000 : ℝ)

private theorem check209 : claim209 := by
  unfold claim209
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim210 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (17451579/50000 : ℝ) ≤ x+d ∧ x+d ≤ (35442621/50000 : ℝ)

private theorem check210 : claim210 := by
  unfold claim210
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim211 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (454265231/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (820286769/1000000 : ℝ)

private theorem check211 : claim211 := by
  unfold claim211
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim212 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (521136637/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (659235363/1000000 : ℝ)

private theorem check212 : claim212 := by
  unfold claim212
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim213 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (102207167/200000 : ℝ) ≤ x+d ∧ x+d ≤ (122704433/200000 : ℝ)

private theorem check213 : claim213 := by
  unfold claim213
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim214 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (132894241/250000 : ℝ) ≤ d → d ≤ (554415669/1000000 : ℝ) → (104313893/200000 : ℝ) ≤ x+d ∧ x+d ≤ (122608107/200000 : ℝ)

private theorem check214 : claim214 := by
  unfold claim214
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (132894241/250000 : ℝ) ≤ (554415669/1000000 : ℝ)) (by norm_num)

def claim215 : Prop :=
  0 ≤ (7971290047/1000000000 : ℝ) ∧ (996/125 : ℝ)^2+(229/1000 : ℝ)^2 ≤ (7971290047/1000000000 : ℝ)^2

private theorem check215 : claim215 := by
  unfold claim215
  norm_num

def claim216 : Prop :=
  (172443570753213741821396221991/45414808899165167616000000000 : ℝ)*(51512879/1000000 : ℝ)+(1/2000 : ℝ) = (649656358965527853821396221991/881620475904000000000000000 : ℝ)-(54129/100 : ℝ)

private theorem check216 : claim216 := by
  unfold claim216
  norm_num

def claim217 : Prop :=
  ∀ x : ℝ, (649656358965527853821396221991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (649788569863106368060947202009/881620475904000000000000000 : ℝ) → |x-(54129/100 : ℝ)| ≤ (2 : ℝ)*(51512879/1000000 : ℝ)+(1/2000 : ℝ) → False

private theorem check217 : claim217 := by
  unfold claim217
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim218 : Prop :=
  ∀ t z : ℝ, (1629 : ℝ) ≤ t → t ≤ (1630 : ℝ) → |z| ≤ (7971290047/1000000000 : ℝ) → |(270783/500 : ℝ)+(2373/20000 : ℝ)*t+z-(54129/100 : ℝ)| ≤ (2 : ℝ)*(51512879/1000000 : ℝ)+(1/2000 : ℝ) → False

private theorem check218 : claim218 := by
  unfold claim218
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim219 : Prop :=
  (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)

private theorem check219 : claim219 := by
  unfold claim219
  norm_num

def claim220 : Prop :=
  ∀ x : ℝ, (-900564847294517523274498009/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (-882442059392292728988925991/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (112923299/500000 : ℝ) ≤ x+d ∧ x+d ≤ (350515701/500000 : ℝ)

private theorem check220 : claim220 := by
  unfold claim220
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim221 : Prop :=
  ∀ x : ℝ, (-882443100791801855499010009/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (-862471831717086980834557991/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (36124137/125000 : ℝ) ≤ x+d ∧ x+d ≤ (85412113/125000 : ℝ)

private theorem check221 : claim221 := by
  unfold claim221
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim222 : Prop :=
  ∀ x : ℝ, (-862472873116596107344642009/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (-840731515708699915306237991/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (4659671/25000 : ℝ) ≤ x+d ∧ x+d ≤ (16293879/25000 : ℝ)

private theorem check222 : claim222 := by
  unfold claim222
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim223 : Prop :=
  ∀ x : ℝ, (-840732557108209041816322009/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (-817303087356263241090301991/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (177621751/500000 : ℝ) ≤ x+d ∧ x+d ≤ (377387249/500000 : ℝ)

private theorem check223 : claim223 := by
  unfold claim223
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim224 : Prop :=
  ∀ x : ℝ, (-817304128755772367600386009/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (-792271844079113894741245991/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (155878889/500000 : ℝ) ≤ x+d ∧ x+d ≤ (320178111/500000 : ℝ)

private theorem check224 : claim224 := by
  unfold claim224
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim225 : Prop :=
  ∀ x : ℝ, (-792272885478623021251330009/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (-765726134304700605220093991/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (116312527/500000 : ℝ) ≤ x+d ∧ x+d ≤ (369525473/500000 : ℝ)

private theorem check225 : claim225 := by
  unfold claim225
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim226 : Prop :=
  ∀ x : ℝ, (-646257889260724938513154009/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (-613551321059813250426109991/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (9399423/50000 : ℝ) ≤ x+d ∧ x+d ≤ (32373677/50000 : ℝ)

private theorem check226 : claim226 := by
  unfold claim226
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim227 : Prop :=
  ∀ x : ℝ, (-613552362459322376936194009/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (-579909803531000242259197991/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (-1345543/2500 : ℝ) ≤ x+d ∧ x+d ≤ (719067/625 : ℝ)

private theorem check227 : claim227 := by
  unfold claim227
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim228 : Prop :=
  ∀ x : ℝ, (-579910844930509368769282009/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (-545434092375603850700029991/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (109093839/250000 : ℝ) ≤ x+d ∧ x+d ≤ (214659161/250000 : ℝ)

private theorem check228 : claim228 := by
  unfold claim228
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim229 : Prop :=
  ∀ x : ℝ, (-545435133775112977210114009/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (-510226748124886043256061991/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (163715239/500000 : ℝ) ≤ x+d ∧ x+d ≤ (356348761/500000 : ℝ)

private theorem check229 : claim229 := by
  unfold claim229
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim230 : Prop :=
  ∀ x : ℝ, (-510227789524395169766146009/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (-474390806121803633624317991/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (5761084/15625 : ℝ) ≤ x+d ∧ x+d ≤ (24547457/31250 : ℝ)

private theorem check230 : claim230 := by
  unfold claim230
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim231 : Prop :=
  ∀ x : ℝ, (-474391847521312760134402009/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (-438029484852742997419261991/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (176998633/500000 : ℝ) ≤ x+d ∧ x+d ≤ (344256367/500000 : ℝ)

private theorem check231 : claim231 := by
  unfold claim231
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim232 : Prop :=
  ∀ x : ℝ, (-438030526252252123929346009/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (-401245902234116341982461991/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (40654443/100000 : ℝ) ≤ x+d ∧ x+d ≤ (76351557/100000 : ℝ)

private theorem check232 : claim232 := by
  unfold claim232
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim233 : Prop :=
  ∀ x : ℝ, (-401246943633625468492546009/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (-364142792494051797427453991/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (176901307/500000 : ℝ) ≤ x+d ∧ x+d ≤ (344469693/500000 : ℝ)

private theorem check233 : claim233 := by
  unfold claim233
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim234 : Prop :=
  ∀ x : ℝ, (-364143833893560923937538009/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (-326822226072752017179901991/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (2311159/100000 : ℝ) ≤ x+d ∧ x+d ≤ (96526841/100000 : ℝ)

private theorem check234 : claim234 := by
  unfold claim234
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim235 : Prop :=
  ∀ x : ℝ, (-326823267472261143689986009/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (-289385336900252920882429991/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (81557783/250000 : ℝ) ≤ x+d ∧ x+d ≤ (174945717/250000 : ℝ)

private theorem check235 : claim235 := by
  unfold claim235
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim236 : Prop :=
  ∀ x : ℝ, (-289386378299762047392514009/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (-251932054017044901602557991/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (972091/2500 : ℝ) ≤ x+d ∧ x+d ≤ (1982469/2500 : ℝ)

private theorem check236 : claim236 := by
  unfold claim236
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim237 : Prop :=
  ∀ x : ℝ, (-251933095416554028112642009/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (-214560838017158036235517991/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (175698277/500000 : ℝ) ≤ x+d ∧ x+d ≤ (366430723/500000 : ℝ)

private theorem check237 : claim237 := by
  unfold claim237
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim238 : Prop :=
  ∀ x : ℝ, (-214561879416667162745602009/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (-177368426852293509055741991/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (187753821/500000 : ℝ) ≤ x+d ∧ x+d ≤ (364230179/500000 : ℝ)

private theorem check238 : claim238 := by
  unfold claim238
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim239 : Prop :=
  ∀ x : ℝ, (-177369468251802635565826009/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (-140449586896584414987517991/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (66554853/250000 : ℝ) ≤ x+d ∧ x+d ≤ (173988647/250000 : ℝ)

private theorem check239 : claim239 := by
  unfold claim239
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim240 : Prop :=
  ∀ x : ℝ, (1124396584396170966476029991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1193516591508567405517570009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (7931358/15625 : ℝ) ≤ x+d ∧ x+d ≤ (46679693/62500 : ℝ)

private theorem check240 : claim240 := by
  unfold claim240
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim241 : Prop :=
  ∀ x : ℝ, (1193515550109058279007485991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1260383331699571985758978009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (7504607/15625 : ℝ) ≤ x+d ∧ x+d ≤ (21837911/31250 : ℝ)

private theorem check241 : claim241 := by
  unfold claim241
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim242 : Prop :=
  ∀ x : ℝ, (1260382290300062859248893991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1324820454406303492610818009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (77807163/500000 : ℝ) ≤ x+d ∧ x+d ≤ (446669837/500000 : ℝ)

private theorem check242 : claim242 := by
  unfold claim242
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim243 : Prop :=
  ∀ x : ℝ, (1324819413006794366100733991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1386655079155502693759746009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (22572983/50000 : ℝ) ≤ x+d ∧ x+d ≤ (36339517/50000 : ℝ)

private theorem check243 : claim243 := by
  unfold claim243
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim244 : Prop :=
  ∀ x : ℝ, (1386654037755993567249661991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1445719290637003781593858009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (224322197/500000 : ℝ) ≤ x+d ∧ x+d ≤ (324819803/500000 : ℝ)

private theorem check244 : claim244 := by
  unfold claim244
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim245 : Prop :=
  ∀ x : ℝ, (1445718249237494655083773991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1501850586886082744711938009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (60736577/125000 : ℝ) ≤ x+d ∧ x+d ≤ (85609673/125000 : ℝ)

private theorem check245 : claim245 := by
  unfold claim245
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim246 : Prop :=
  ∀ x : ℝ, (1501849545486573618201853991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1554892314219458088975106009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (48351783/100000 : ℝ) ≤ x+d ∧ x+d ≤ (68472817/100000 : ℝ)

private theorem check246 : claim246 := by
  unfold claim246
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim247 : Prop :=
  ∀ x : ℝ, (1554891272819948962465021991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1604694092933672212036354009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (230770951/500000 : ℝ) ≤ x+d ∧ x+d ≤ (334400049/500000 : ℝ)

private theorem check247 : claim247 := by
  unfold claim247
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim248 : Prop :=
  ∀ x : ℝ, (1604693051534163085526269991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1651112228990115313376002009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (5654589/12500 : ℝ) ≤ x+d ∧ x+d ≤ (8182461/12500 : ℝ)

private theorem check248 : claim248 := by
  unfold claim248
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim249 : Prop :=
  ∀ x : ℝ, (1651111187590606186865917991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1694010113680035735862018009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (45478649/100000 : ℝ) ≤ x+d ∧ x+d ≤ (68364551/100000 : ℝ)

private theorem check249 : claim249 := by
  unfold claim249
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim250 : Prop :=
  ∀ x : ℝ, (1694009072280526609351933991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1733258606406518193748738009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (220074103/500000 : ℝ) ≤ x+d ∧ x+d ≤ (327213897/500000 : ℝ)

private theorem check250 : claim250 := by
  unfold claim250
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim251 : Prop :=
  ∀ x : ℝ, (1733257565007009067238653991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1768736404556893372013314009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (107248431/250000 : ℝ) ≤ x+d ∧ x+d ≤ (166791569/250000 : ℝ)

private theorem check251 : claim251 := by
  unfold claim251
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim252 : Prop :=
  ∀ x : ℝ, (1768735363157384245503229991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1800330393372060547906306009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (116564931/250000 : ℝ) ≤ x+d ∧ x+d ≤ (168301569/250000 : ℝ)

private theorem check252 : claim252 := by
  unfold claim252
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim253 : Prop :=
  ∀ x : ℝ, (1800329351972551421396221991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1827935980085056060947202009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (219131871/500000 : ℝ) ≤ x+d ∧ x+d ≤ (322158129/500000 : ℝ)

private theorem check253 : claim253 := by
  unfold claim253
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim254 : Prop :=
  ∀ x : ℝ, (1827934938685546934437117991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1851457409842697889315586009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (105525643/250000 : ℝ) ≤ x+d ∧ x+d ≤ (184951357/250000 : ℝ)

private theorem check254 : claim254 := by
  unfold claim254
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim255 : Prop :=
  ∀ x : ℝ, (1851456368443188762805501991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1870808061193912456215298009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (101472891/250000 : ℝ) ≤ x+d ∧ x+d ≤ (174939109/250000 : ℝ)

private theorem check255 : claim255 := by
  unfold claim255
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim256 : Prop :=
  ∀ x : ℝ, (1870807019794403329705213991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1885910718616256141318914009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (187543129/500000 : ℝ) ≤ x+d ∧ x+d ≤ (337221871/500000 : ℝ)

private theorem check256 : claim256 := by
  unfold claim256
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim257 : Prop :=
  ∀ x : ℝ, (1885909677216747014808829991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1896697830448091434097410009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (208348307/500000 : ℝ) ≤ x+d ∧ x+d ≤ (332193693/500000 : ℝ)

private theorem check257 : claim257 := by
  unfold claim257
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim258 : Prop :=
  ∀ x : ℝ, (1896696789048582307587325991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1903111736152713212353282009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ) → (20750027/50000 : ℝ) ≤ x+d ∧ x+d ≤ (33172273/50000 : ℝ)

private theorem check258 : claim258 := by
  unfold claim258
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (446392250745203677481523970009/881620475904000000000000000 : ℝ) ≤ (565343429031806588582741245991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim259 : Prop :=
  (56711882623839/250000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (14041057790633/20000000000 : ℝ)

private theorem check259 : claim259 := by
  unfold claim259
  norm_num

def claim260 : Prop :=
  (289971376766839/1000000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (342148918244489/500000000000 : ℝ)

private theorem check260 : claim260 := by
  unfold claim260
  norm_num

def claim261 : Prop :=
  (187340461271509/1000000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (652733440760461/1000000000000 : ℝ)

private theorem check261 : claim261 := by
  unfold claim261
  norm_num

def claim262 : Prop :=
  (14246821959707/40000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (755728119265131/1000000000000 : ℝ)

private theorem check262 : claim262 := by
  unfold claim262
  norm_num

def claim263 : Prop :=
  (312656432681061/1000000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (641283268986297/1000000000000 : ℝ)

private theorem check263 : claim263 := by
  unfold claim263
  norm_num

def claim264 : Prop :=
  (233493598548073/1000000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (739949600674683/1000000000000 : ℝ)

private theorem check264 : claim264 := by
  unfold claim264
  norm_num

def claim265 : Prop :=
  (47171099118263/250000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (20256455422677/31250000000 : ℝ)

private theorem check265 : claim265 := by
  unfold claim265
  norm_num

def claim266 : Prop :=
  (-537559422256751/1000000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (575601568233337/500000000000 : ℝ)

private theorem check266 : claim266 := by
  unfold claim266
  norm_num

def claim267 : Prop :=
  (109248507202133/250000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (859294421736871/1000000000000 : ℝ)

private theorem check267 : claim267 := by
  unfold claim267
  norm_num

def claim268 : Prop :=
  (16400460800037/50000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (356658097401077/500000000000 : ℝ)

private theorem check268 : claim268 := by
  unfold claim268
  norm_num

def claim269 : Prop :=
  (369247466190279/1000000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (393048680997181/500000000000 : ℝ)

private theorem check269 : claim269 := by
  unfold claim269
  norm_num

def claim270 : Prop :=
  (35449411245529/100000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (689050824183901/1000000000000 : ℝ)

private theorem check270 : claim270 := by
  unfold claim270
  norm_num

def claim271 : Prop :=
  (2543747210999/6250000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (47750776028057/62500000000 : ℝ)

private theorem check271 : claim271 := by
  unfold claim271
  norm_num

def claim272 : Prop :=
  (88553913158197/250000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (344697254876731/500000000000 : ℝ)

private theorem check272 : claim272 := by
  unfold claim272
  norm_num

def claim273 : Prop :=
  (939291874003/40000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (96568144862641/100000000000 : ℝ)

private theorem check273 : claim273 := by
  unfold claim273
  norm_num

def claim274 : Prop :=
  (163279687562691/500000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (700153574843697/1000000000000 : ℝ)

private theorem check274 : claim274 := by
  unfold claim274
  norm_num

def claim275 : Prop :=
  (194561080402857/500000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (198328960779751/250000000000 : ℝ)

private theorem check275 : claim275 := by
  unfold claim275
  norm_num

def claim276 : Prop :=
  (175819962786227/500000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (91643400849917/125000000000 : ℝ)

private theorem check276 : claim276 := by
  unfold claim276
  norm_num

def claim277 : Prop :=
  (75141765430607/200000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (182175932391519/250000000000 : ℝ)

private theorem check277 : claim277 := by
  unfold claim277
  norm_num

def claim278 : Prop :=
  (266378721038579/1000000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (696155773146657/1000000000000 : ℝ)

private theorem check278 : claim278 := by
  unfold claim278
  norm_num

def claim279 : Prop :=
  (253126568325191/500000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (372799856276859/500000000000 : ℝ)

private theorem check279 : claim279 := by
  unfold claim279
  norm_num

def claim280 : Prop :=
  (95773045476721/200000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (174364844161001/250000000000 : ℝ)

private theorem check280 : claim280 := by
  unfold claim280
  norm_num

def claim281 : Prop :=
  (7705580798551/50000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (891910053377227/1000000000000 : ℝ)

private theorem check281 : claim281 := by
  unfold claim281
  norm_num

def claim282 : Prop :=
  (449886812506613/1000000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (362643814982321/500000000000 : ℝ)

private theorem check282 : claim282 := by
  unfold claim282
  norm_num

def claim283 : Prop :=
  (44700455145251/100000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (129613351700047/200000000000 : ℝ)

private theorem check283 : claim283 := by
  unfold claim283
  norm_num

def claim284 : Prop :=
  (96837821026123/200000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (170809385361533/250000000000 : ℝ)

private theorem check284 : claim284 := by
  unfold claim284
  norm_num

def claim285 : Prop :=
  (481754155229273/1000000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (683024659124237/1000000000000 : ℝ)

private theorem check285 : claim285 := by
  unfold claim285
  norm_num

def claim286 : Prop :=
  (459721738320411/1000000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (133407284644579/200000000000 : ℝ)

private theorem check286 : claim286 := by
  unfold claim286
  norm_num

def claim287 : Prop :=
  (225247152696287/500000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (652776716314033/1000000000000 : ℝ)

private theorem check287 : claim287 := by
  unfold claim287
  norm_num

def claim288 : Prop :=
  (90573003479519/200000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (170443173846549/250000000000 : ℝ)

private theorem check288 : claim288 := by
  unfold claim288
  norm_num

def claim289 : Prop :=
  (87636442963283/200000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (652506321391217/1000000000000 : ℝ)

private theorem check289 : claim289 := by
  unfold claim289
  norm_num

def claim290 : Prop :=
  (213493745619773/500000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (665200284810037/1000000000000 : ℝ)

private theorem check290 : claim290 := by
  unfold claim290
  norm_num

def claim291 : Prop :=
  (464217654970223/1000000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (41950002702073/62500000000 : ℝ)

private theorem check291 : claim291 := by
  unfold claim291
  norm_num

def claim292 : Prop :=
  (436190360645399/1000000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (128454837792769/200000000000 : ℝ)

private theorem check292 : claim292 := by
  unfold claim292
  norm_num

def claim293 : Prop :=
  (420002510877403/1000000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (737732046639021/1000000000000 : ℝ)

private theorem check293 : claim293 := by
  unfold claim293
  norm_num

def claim294 : Prop :=
  (16150782156751/40000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (27906254994841/40000000000 : ℝ)

private theorem check294 : claim294 := by
  unfold claim294
  norm_num

def claim295 : Prop :=
  (186473558676573/500000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (672321731912397/1000000000000 : ℝ)

private theorem check295 : claim295 := by
  unfold claim295
  norm_num

def claim296 : Prop :=
  (25909077362667/62500000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (41390515334173/62500000000 : ℝ)

private theorem check296 : claim296 := by
  unfold claim296
  norm_num

def claim297 : Prop :=
  (206420944335127/500000000000 : ℝ) ≤ (1147536405636679/2000000000000 : ℝ) ∧ (1147536405636679/2000000000000 : ℝ) ≤ (330647041898147/500000000000 : ℝ)

private theorem check297 : claim297 := by
  unfold claim297
  norm_num

def claim298 : Prop :=
  (209636824116318894783046909991/53210864156922372096000000000 : ℝ)*(60355749/1000000 : ℝ)+(1/2000 : ℝ) = (651313254185894574783046909991/881620475904000000000000000 : ℝ)-(250491/500 : ℝ)

private theorem check298 : claim298 := by
  unfold claim298
  norm_num

def claim299 : Prop :=
  ∀ x : ℝ, (651313254185894574783046909991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (651371111168339841817549570009/881620475904000000000000000 : ℝ) → |x-(250491/500 : ℝ)| ≤ (2 : ℝ)*(60355749/1000000 : ℝ)+(1/2000 : ℝ) → False

private theorem check299 : claim299 := by
  unfold claim299
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim300 : Prop :=
  ∀ t z : ℝ, (1646 : ℝ) ≤ t → t ≤ (1647 : ℝ) → |z| ≤ (7971290047/1000000000 : ℝ) → |(270783/500 : ℝ)+(2373/20000 : ℝ)*t+z-(250491/500 : ℝ)| ≤ (2 : ℝ)*(60355749/1000000 : ℝ)+(1/2000 : ℝ) → False

private theorem check300 : claim300 := by
  unfold claim300
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim301 : Prop :=
  (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)

private theorem check301 : claim301 := by
  unfold claim301
  norm_num

def claim302 : Prop :=
  ∀ x : ℝ, (1260382290300062859248893991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1324820454406303492610818009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (440790489/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (690819511/1000000 : ℝ)

private theorem check302 : claim302 := by
  unfold claim302
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim303 : Prop :=
  ∀ x : ℝ, (1324819413006794366100733991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1386655079155502693759746009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (101612387/200000 : ℝ) ≤ x+d ∧ x+d ≤ (133135213/200000 : ℝ)

private theorem check303 : claim303 := by
  unfold claim303
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim304 : Prop :=
  ∀ x : ℝ, (1445718249237494655083773991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1501850586886082744711938009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (259330119/500000 : ℝ) ≤ x+d ∧ x+d ≤ (309903881/500000 : ℝ)

private theorem check304 : claim304 := by
  unfold claim304
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim305 : Prop :=
  ∀ x : ℝ, (1501849545486573618201853991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1554892314219458088975106009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (132894241/250000 : ℝ) ≤ x+d ∧ x+d ≤ (156013259/250000 : ℝ)

private theorem check305 : claim305 := by
  unfold claim305
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim306 : Prop :=
  ∀ x : ℝ, (1554891272819948962465021991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1604694092933672212036354009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (498293597/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (601092403/1000000 : ℝ)

private theorem check306 : claim306 := by
  unfold claim306
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim307 : Prop :=
  ∀ x : ℝ, (1604693051534163085526269991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1651112228990115313376002009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (132540339/250000 : ℝ) ≤ x+d ∧ x+d ≤ (156950661/250000 : ℝ)

private theorem check307 : claim307 := by
  unfold claim307
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim308 : Prop :=
  ∀ x : ℝ, (1651111187590606186865917991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1694010113680035735862018009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (235842633/500000 : ℝ) ≤ x+d ∧ x+d ≤ (344211367/500000 : ℝ)

private theorem check308 : claim308 := by
  unfold claim308
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim309 : Prop :=
  ∀ x : ℝ, (1694009072280526609351933991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1733258606406518193748738009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (129526031/250000 : ℝ) ≤ x+d ∧ x+d ≤ (161847469/250000 : ℝ)

private theorem check309 : claim309 := by
  unfold claim309
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim310 : Prop :=
  ∀ x : ℝ, (1733257565007009067238653991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1768736404556893372013314009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (528723509/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (633370491/1000000 : ℝ)

private theorem check310 : claim310 := by
  unfold claim310
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim311 : Prop :=
  ∀ x : ℝ, (1768735363157384245503229991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1800330393372060547906306009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (260433329/500000 : ℝ) ≤ x+d ∧ x+d ≤ (308968671/500000 : ℝ)

private theorem check311 : claim311 := by
  unfold claim311
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim312 : Prop :=
  ∀ x : ℝ, (1800329351972551421396221991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1827935980085056060947202009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (525095589/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (618472411/1000000 : ℝ)

private theorem check312 : claim312 := by
  unfold claim312
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim313 : Prop :=
  ∀ x : ℝ, (1870807019794403329705213991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1885910718616256141318914009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (470116377/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (611041623/1000000 : ℝ)

private theorem check313 : claim313 := by
  unfold claim313
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim314 : Prop :=
  ∀ x : ℝ, (1885909677216747014808829991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1896697830448091434097410009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (7541379/15625 : ℝ) ≤ x+d ∧ x+d ≤ (9485996/15625 : ℝ)

private theorem check314 : claim314 := by
  unfold claim314
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim315 : Prop :=
  ∀ x : ℝ, (1896696789048582307587325991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1903111736152713212353282009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (252087397/500000 : ℝ) ≤ x+d ∧ x+d ≤ (309997603/500000 : ℝ)

private theorem check315 : claim315 := by
  unfold claim315
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim316 : Prop :=
  ∀ x : ℝ, (1903110694753204085843197991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1905110787615612135054082009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (256067287/500000 : ℝ) ≤ x+d ∧ x+d ≤ (306183713/500000 : ℝ)

private theorem check316 : claim316 := by
  unfold claim316
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim317 : Prop :=
  ∀ x : ℝ, (1895689211469391830721789991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1902639991338673863367426009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (521503769/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (625904231/1000000 : ℝ)

private theorem check317 : claim317 := by
  unfold claim317
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim318 : Prop :=
  ∀ x : ℝ, (1884238389792797298509053991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1895690252868900957231874009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (9689067/200000 : ℝ) ≤ x+d ∧ x+d ≤ (193375733/200000 : ℝ)

private theorem check318 : claim318 := by
  unfold claim318
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim319 : Prop :=
  ∀ x : ℝ, (1868280952486988145558781991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1884239431192306425019138009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (23340981/50000 : ℝ) ≤ x+d ∧ x+d ≤ (31646419/50000 : ℝ)

private theorem check319 : claim319 := by
  unfold claim319
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim320 : Prop :=
  ∀ x : ℝ, (1822878086918042458948861991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1847823193261882406918914009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (62505683/125000 : ℝ) ≤ x+d ∧ x+d ≤ (75017567/125000 : ℝ)

private theorem check320 : claim320 := by
  unfold claim320
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim321 : Prop :=
  ∀ x : ℝ, (1793475736799263344977149991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1822879128317551585458946009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (497318279/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (600501721/1000000 : ℝ)

private theorem check321 : claim321 := by
  unfold claim321
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim322 : Prop :=
  ∀ x : ℝ, (1759652973105784974296317991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1793476778199654091963138009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (381995423/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (697476577/1000000 : ℝ)

private theorem check322 : claim322 := by
  unfold claim322
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim323 : Prop :=
  ∀ x : ℝ, (1721458535500925668353277991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1759654014505294100806402009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (241139487/500000 : ℝ) ≤ x+d ∧ x+d ≤ (298243513/500000 : ℝ)

private theorem check323 : claim323 := by
  unfold claim323
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim324 : Prop :=
  ∀ x : ℝ, (1678951991417109183046909991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1721459576900434794863362009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (426156331/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (554415669/1000000 : ℝ)

private theorem check324 : claim324 := by
  unfold claim324
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim325 : Prop :=
  ∀ x : ℝ, (1632203662996857491039485991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1678953032816618309556994009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (440625751/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (561338249/1000000 : ℝ)

private theorem check325 : claim325 := by
  unfold claim325
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim326 : Prop :=
  ∀ x : ℝ, (1581294528104443747255549991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (1632204704396366617549570009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (17451579/50000 : ℝ) ≤ x+d ∧ x+d ≤ (35442621/50000 : ℝ)

private theorem check326 : claim326 := by
  unfold claim326
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim327 : Prop :=
  ∀ x : ℝ, (595985781118293927355645991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (689109721271699469769474009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (454265231/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (820286769/1000000 : ℝ)

private theorem check327 : claim327 := by
  unfold claim327
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim328 : Prop :=
  ∀ x : ℝ, (500837874517092057375997991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (595986822517803053865730009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (521136637/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (659235363/1000000 : ℝ)

private theorem check328 : claim328 := by
  unfold claim328
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim329 : Prop :=
  ∀ x : ℝ, (403876609177202926617853991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (500838915916601183886082009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (102207167/200000 : ℝ) ≤ x+d ∧ x+d ≤ (122704433/200000 : ℝ)

private theorem check329 : claim329 := by
  unfold claim329
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim330 : Prop :=
  ∀ x : ℝ, (305319345766983842448637991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (403877650576712053127938009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ) → (104313893/200000 : ℝ) ≤ x+d ∧ x+d ≤ (122608107/200000 : ℝ)

private theorem check330 : claim330 := by
  unfold claim330
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (467147286435796901837798146009/881620475904000000000000000 : ℝ) ≤ (487062746375514104981136637991/881620475904000000000000000 : ℝ)) (by norm_num)

def claim331 : Prop :=
  (15713688398551/50000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (814403901377227/1000000000000 : ℝ)

private theorem check331 : claim331 := by
  unfold claim331
  norm_num

def claim332 : Prop :=
  (427682522506613/1000000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (371489959982321/500000000000 : ℝ)

private theorem check332 : claim332 := by
  unfold claim332
  norm_num

def claim333 : Prop :=
  (93276693026123/200000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (167185295361533/250000000000 : ℝ)

private theorem check333 : claim333 := by
  unfold claim333
  norm_num

def claim334 : Prop :=
  (483575753229273/1000000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (668587061124237/1000000000000 : ℝ)

private theorem check334 : claim334 := by
  unfold claim334
  norm_num

def claim335 : Prop :=
  (445074530320411/1000000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (130145526244579/200000000000 : ℝ)

private theorem check335 : claim335 := by
  unfold claim335
  norm_num

def claim336 : Prop :=
  (239734198696287/500000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (674802624314033/1000000000000 : ℝ)

private theorem check336 : claim336 := by
  unfold claim336
  norm_num

def claim337 : Prop :=
  (72279111879519/200000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (198729538346549/250000000000 : ℝ)

private theorem check337 : claim337 := by
  unfold claim337
  norm_num

def claim338 : Prop :=
  (90299151363283/200000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (710110779391217/1000000000000 : ℝ)

private theorem check338 : claim338 := by
  unfold claim338
  norm_num

def claim339 : Prop :=
  (237197142619773/500000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (683727490810037/1000000000000 : ℝ)

private theorem check339 : claim339 := by
  unfold claim339
  norm_num

def claim340 : Prop :=
  (470289746970223/1000000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (41529121952073/62500000000 : ℝ)

private theorem check340 : claim340 := by
  unfold claim340
  norm_num

def claim341 : Prop :=
  (476334296645399/1000000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (132623650592769/200000000000 : ℝ)

private theorem check341 : claim341 := by
  unfold claim341
  norm_num

def claim342 : Prop :=
  (198757556676573/500000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (679381735912397/1000000000000 : ℝ)

private theorem check342 : claim342 := by
  unfold claim342
  norm_num

def claim343 : Prop :=
  (26141852237667/62500000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (41699490459173/62500000000 : ℝ)

private theorem check343 : claim343 := by
  unfold claim343
  norm_num

def claim344 : Prop :=
  (222053218335127/500000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (337876767898147/500000000000 : ℝ)

private theorem check344 : claim344 := by
  unfold claim344
  norm_num

def claim345 : Prop :=
  (114964433974477/250000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (165081175165969/250000000000 : ℝ)

private theorem check345 : claim345 := by
  unfold claim345
  norm_num

def claim346 : Prop :=
  (58393240219821/125000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (337976864333139/500000000000 : ℝ)

private theorem check346 : claim346 := by
  unfold claim346
  norm_num

def claim347 : Prop :=
  (-25807566457959/62500000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (1423957585046187/1000000000000 : ℝ)

private theorem check347 : claim347 := by
  unfold claim347
  norm_num

def claim348 : Prop :=
  (76325699010513/200000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (142772623033441/200000000000 : ℝ)

private theorem check348 : claim348 := by
  unfold claim348
  norm_num

def claim349 : Prop :=
  (223951244539073/500000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (129623985299837/200000000000 : ℝ)

private theorem check349 : claim349 := by
  unfold claim349
  norm_num

def claim350 : Prop :=
  (443659412505563/1000000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (650058646847687/1000000000000 : ℝ)

private theorem check350 : claim350 := by
  unfold claim350
  norm_num

def claim351 : Prop :=
  (111110525427033/500000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (853220723160471/1000000000000 : ℝ)

private theorem check351 : claim351 := by
  unfold claim351
  norm_num

def claim352 : Prop :=
  (423179517166849/1000000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (162909486038339/250000000000 : ℝ)

private theorem check352 : claim352 := by
  unfold claim352
  norm_num

def claim353 : Prop :=
  (180037277079867/500000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (308320222130249/500000000000 : ℝ)

private theorem check353 : claim353 := by
  unfold claim353
  norm_num

def claim354 : Prop :=
  (94591402066719/250000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (309921314858627/500000000000 : ℝ)

private theorem check354 : claim354 := by
  unfold claim354
  norm_num

def claim355 : Prop :=
  (10454393232727/62500000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (886968716672463/1000000000000 : ℝ)

private theorem check355 : claim355 := by
  unfold claim355
  norm_num

def claim356 : Prop :=
  (67618330678939/250000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (7832976763113/7812500000 : ℝ)

private theorem check356 : claim356 := by
  unfold claim356
  norm_num

def claim357 : Prop :=
  (225705880842421/500000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (90964517195397/125000000000 : ℝ)

private theorem check357 : claim357 := by
  unfold claim357
  norm_num

def claim358 : Prop :=
  (229612540784777/500000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (664306722295237/1000000000000 : ℝ)

private theorem check358 : claim358 := by
  unfold claim358
  norm_num

def claim359 : Prop :=
  (95075264460323/200000000000 : ℝ) ≤ (1100216197489771/2000000000000 : ℝ) ∧ (1100216197489771/2000000000000 : ℝ) ≤ (658429253327891/1000000000000 : ℝ)

private theorem check359 : claim359 := by
  unfold claim359
  norm_num

def claim360 : Prop :=
  0 ≤ (2026388413/250000000 : ℝ) ∧ (81/10 : ℝ)^2+(3/10 : ℝ)^2 ≤ (2026388413/250000000 : ℝ)^2

private theorem check360 : claim360 := by
  unfold claim360
  norm_num

def claim361 : Prop :=
  (16565372502518324867930721435954803/4526144084577280000000000000000000 : ℝ)*(51512879/1000000 : ℝ)+(1/2000 : ℝ) = (64125494207478324867930721435954803/87864320000000000000000000000000 : ℝ)-(54129/100 : ℝ)

private theorem check361 : claim361 := by
  unfold claim361
  norm_num

def claim362 : Prop :=
  ∀ x : ℝ, (64125494207478324867930721435954803/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (64128900541877699779749278564045197/87864320000000000000000000000000 : ℝ) → |x-(54129/100 : ℝ)| ≤ (2 : ℝ)*(51512879/1000000 : ℝ)+(1/2000 : ℝ) → False

private theorem check362 : claim362 := by
  unfold claim362
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim363 : Prop :=
  ∀ t z : ℝ, (1629 : ℝ) ≤ t → t ≤ (1630 : ℝ) → |z| ≤ (2026388413/250000000 : ℝ) → |(5417/10 : ℝ)+(3/25 : ℝ)*t+z-(54129/100 : ℝ)| ≤ (2 : ℝ)*(51512879/1000000 : ℝ)+(1/2000 : ℝ) → False

private theorem check363 : claim363 := by
  unfold claim363
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim364 : Prop :=
  (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)

private theorem check364 : claim364 := by
  unfold claim364
  norm_num

def claim365 : Prop :=
  ∀ x : ℝ, (-709743889454069341349278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-706100534747493062490721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (112923299/500000 : ℝ) ≤ x+d ∧ x+d ≤ (350515701/500000 : ℝ)

private theorem check365 : claim365 := by
  unfold claim365
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim366 : Prop :=
  ∀ x : ℝ, (-706100635396330067109278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-700833226730887960410721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (36124137/125000 : ℝ) ≤ x+d ∧ x+d ≤ (85412113/125000 : ℝ)

private theorem check366 : claim366 := by
  unfold claim366
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim367 : Prop :=
  ∀ x : ℝ, (-700833327379724965029278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-693953979703829129050721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (4659671/25000 : ℝ) ≤ x+d ∧ x+d ≤ (16293879/25000 : ℝ)

private theorem check367 : claim367 := by
  unfold claim367
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim368 : Prop :=
  ∀ x : ℝ, (-693954080352753997989278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-685478616202858576730721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (177621751/500000 : ℝ) ≤ x+d ∧ x+d ≤ (377387249/500000 : ℝ)

private theorem check368 : claim368 := by
  unfold claim368
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim369 : Prop :=
  ∀ x : ℝ, (-685478716851783445669278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-675426629707515600730721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (155878889/500000 : ℝ) ≤ x+d ∧ x+d ≤ (320178111/500000 : ℝ)

private theorem check369 : claim369 := by
  unfold claim369
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim370 : Prop :=
  ∀ x : ℝ, (-675426730356440469669278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-663821140306812573530721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (116312527/500000 : ℝ) ≤ x+d ∧ x+d ≤ (369525473/500000 : ℝ)

private theorem check370 : claim370 := by
  unfold claim370
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim371 : Prop :=
  ∀ x : ℝ, (-602450363963926032549278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-583546798648558196570721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (9399423/50000 : ℝ) ≤ x+d ∧ x+d ≤ (32373677/50000 : ℝ)

private theorem check371 : claim371 := by
  unfold claim371
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim372 : Prop :=
  ∀ x : ℝ, (-583546899297395201189278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-563301157513798588250721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (-1345543/2500 : ℝ) ≤ x+d ∧ x+d ≤ (719067/625 : ℝ)

private theorem check372 : claim372 := by
  unfold claim372
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim373 : Prop :=
  ∀ x : ℝ, (-563301258162723457189278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-541759905531334946650721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (109093839/250000 : ℝ) ≤ x+d ∧ x+d ≤ (214659161/250000 : ℝ)

private theorem check373 : claim373 := by
  unfold claim373
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim374 : Prop :=
  ∀ x : ℝ, (-541760006180259815589278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-518972588316458909530721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (163715239/500000 : ℝ) ≤ x+d ∧ x+d ≤ (356348761/500000 : ℝ)

private theorem check374 : claim374 := by
  unfold claim374
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim375 : Prop :=
  ∀ x : ℝ, (-518972688965295914149278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-494991617364652629850721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (5761084/15625 : ℝ) ≤ x+d ∧ x+d ≤ (24547457/31250 : ℝ)

private theorem check375 : claim375 := by
  unfold claim375
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim376 : Prop :=
  ∀ x : ℝ, (-494991718013577498789278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-469872149750397761370721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (176998633/500000 : ℝ) ≤ x+d ∧ x+d ≤ (344256367/500000 : ℝ)

private theorem check376 : claim376 := by
  unfold claim376
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim377 : Prop :=
  ∀ x : ℝ, (-469872250399322630309278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-443671960944099444570721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (40654443/100000 : ℝ) ≤ x+d ∧ x+d ≤ (76351557/100000 : ℝ)

private theorem check377 : claim377 := by
  unfold claim377
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim378 : Prop :=
  ∀ x : ℝ, (-443672061592936449189278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-416451312383598252890721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (176901307/500000 : ℝ) ≤ x+d ∧ x+d ≤ (344469693/500000 : ℝ)

private theorem check378 : claim378 := by
  unfold claim378
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim379 : Prop :=
  ∀ x : ℝ, (-416451413032523121829278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-388272812336977714010721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (2311159/100000 : ℝ) ≤ x+d ∧ x+d ≤ (96526841/100000 : ℝ)

private theorem check379 : claim379 := by
  unfold claim379
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim380 : Prop :=
  ∀ x : ℝ, (-388272912985902582949278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-359201272242380230490721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (81557783/250000 : ℝ) ≤ x+d ∧ x+d ≤ (174945717/250000 : ℝ)

private theorem check380 : claim380 := by
  unfold claim380
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim381 : Prop :=
  ∀ x : ℝ, (-359201372891305099429278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-329303557570185562970721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (972091/2500 : ℝ) ≤ x+d ∧ x+d ≤ (1982469/2500 : ℝ)

private theorem check381 : claim381 := by
  unfold claim381
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim382 : Prop :=
  ∀ x : ℝ, (-329303658219110431909278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-298648434056233342810721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (175698277/500000 : ℝ) ≤ x+d ∧ x+d ≤ (366430723/500000 : ℝ)

private theorem check382 : claim382 := by
  unfold claim382
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim383 : Prop :=
  ∀ x : ℝ, (-298648534705070347429278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-267306409506244535130721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (187753821/500000 : ℝ) ≤ x+d ∧ x+d ≤ (364230179/500000 : ℝ)

private theorem check383 : claim383 := by
  unfold claim383
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim384 : Prop :=
  ∀ x : ℝ, (-267306510155081539749278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-235349571488895640410721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (66554853/250000 : ℝ) ≤ x+d ∧ x+d ≤ (173988647/250000 : ℝ)

private theorem check384 : claim384 := by
  unfold claim384
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim385 : Prop :=
  ∀ x : ℝ, (-372573654747901589669278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-343044414574978144090721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (7931358/15625 : ℝ) ≤ x+d ∧ x+d ≤ (46679693/62500 : ℝ)

private theorem check385 : claim385 := by
  unfold claim385
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim386 : Prop :=
  ∀ x : ℝ, (-401245863036952229029278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-372573554099064585050721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (7504607/15625 : ℝ) ≤ x+d ∧ x+d ≤ (21837911/31250 : ℝ)

private theorem check386 : claim386 := by
  unfold claim386
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim387 : Prop :=
  ∀ x : ℝ, (-428995193144699239589278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-401245762388115224410721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (77807163/500000 : ℝ) ≤ x+d ∧ x+d ≤ (446669837/500000 : ℝ)

private theorem check387 : claim387 := by
  unfold claim387
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim388 : Prop :=
  ∀ x : ℝ, (-455757820638475295909278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-428995092495774370650721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (22572983/50000 : ℝ) ≤ x+d ∧ x+d ≤ (36339517/50000 : ℝ)

private theorem check388 : claim388 := by
  unfold claim388
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim389 : Prop :=
  ∀ x : ℝ, (-481472190697528495269278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-455757719989638291290721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (224322197/500000 : ℝ) ≤ x+d ∧ x+d ≤ (324819803/500000 : ℝ)

private theorem check389 : claim389 := by
  unfold claim389
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim390 : Prop :=
  ∀ x : ℝ, (-506079159367129898149278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-481472090048691490650721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (60736577/125000 : ℝ) ≤ x+d ∧ x+d ≤ (85609673/125000 : ℝ)

private theorem check390 : claim390 := by
  unfold claim390
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim391 : Prop :=
  ∀ x : ℝ, (-529522129891312641189278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-506079058718205029210721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (48351783/100000 : ℝ) ≤ x+d ∧ x+d ≤ (68472817/100000 : ℝ)

private theorem check391 : claim391 := by
  unfold claim391
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim392 : Prop :=
  ∀ x : ℝ, (-551747182646189031589278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-529522029242475636570721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (230770951/500000 : ℝ) ≤ x+d ∧ x+d ≤ (334400049/500000 : ℝ)

private theorem check392 : claim392 := by
  unfold claim392
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim393 : Prop :=
  ∀ x : ℝ, (-572703199302251239589278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-551747081997352026970721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (5654589/12500 : ℝ) ≤ x+d ∧ x+d ≤ (8182461/12500 : ℝ)

private theorem check393 : claim393 := by
  unfold claim393
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim394 : Prop :=
  ∀ x : ℝ, (-592341980366095478949278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-572703098653326370650721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (45478649/100000 : ℝ) ≤ x+d ∧ x+d ≤ (68364551/100000 : ℝ)

private theorem check394 : claim394 := by
  unfold claim394
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim395 : Prop :=
  ∀ x : ℝ, (-610618356018450028709278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-592341879717170610010721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (220074103/500000 : ℝ) ≤ x+d ∧ x+d ≤ (327213897/500000 : ℝ)

private theorem check395 : claim395 := by
  unfold claim395
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim396 : Prop :=
  ∀ x : ℝ, (-627490290004244286629278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-610618255369613024090721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (107248431/250000 : ℝ) ≤ x+d ∧ x+d ≤ (166791569/250000 : ℝ)

private theorem check396 : claim396 := by
  unfold claim396
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim397 : Prop :=
  ∀ x : ℝ, (-642918976371137224869278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-627490189355407282010721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (116564931/250000 : ℝ) ≤ x+d ∧ x+d ≤ (168301569/250000 : ℝ)

private theorem check397 : claim397 := by
  unfold claim397
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim398 : Prop :=
  ∀ x : ℝ, (-656868928521675132069278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-642918875722300220250721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (219131871/500000 : ℝ) ≤ x+d ∧ x+d ≤ (322158129/500000 : ℝ)

private theorem check398 : claim398 := by
  unfold claim398
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim399 : Prop :=
  ∀ x : ℝ, (-669308061242366393509278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-656868827872750263130721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (105525643/250000 : ℝ) ≤ x+d ∧ x+d ≤ (184951357/250000 : ℝ)

private theorem check399 : claim399 := by
  unfold claim399
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim400 : Prop :=
  ∀ x : ℝ, (-680207764056945450149278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-669307960593441524570721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (101472891/250000 : ℝ) ≤ x+d ∧ x+d ≤ (174939109/250000 : ℝ)

private theorem check400 : claim400 := by
  unfold claim400
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim401 : Prop :=
  ∀ x : ℝ, (-689542967364306663589278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-680207663408108445530721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (187543129/500000 : ℝ) ≤ x+d ∧ x+d ≤ (337221871/500000 : ℝ)

private theorem check401 : claim401 := by
  unfold claim401
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim402 : Prop :=
  ∀ x : ℝ, (-697292199857310250149278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-689542866715469658970721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (208348307/500000 : ℝ) ≤ x+d ∧ x+d ≤ (332193693/500000 : ℝ)

private theorem check402 : claim402 := by
  unfold claim402
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim403 : Prop :=
  ∀ x : ℝ, (-703437638070614565029278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-697292099208385381210721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ) → (20750027/50000 : ℝ) ≤ x+d ∧ x+d ≤ (33172273/50000 : ℝ)

private theorem check403 : claim403 := by
  unfold claim403
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (44973109804927741589669278564045197/87864320000000000000000000000000 : ℝ) ≤ (56939890633506555600730721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim404 : Prop :=
  (23388285874107/100000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (354554563639833/500000000000 : ℝ)

private theorem check404 : claim404 := by
  unfold claim404
  norm_num

def claim405 : Prop :=
  (148484704269463/500000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (138266632946917/200000000000 : ℝ)

private theorem check405 : claim405 := by
  unfold claim405
  norm_num

def claim406 : Prop :=
  (194284858562179/1000000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (659731472532441/1000000000000 : ℝ)

private theorem check406 : claim406 := by
  unfold claim406
  norm_num

def claim407 : Prop :=
  (90761265222507/250000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (762672516555693/1000000000000 : ℝ)

private theorem check407 : claim407 := by
  unfold claim407
  norm_num

def claim408 : Prop :=
  (319444933381353/1000000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (324078890441771/500000000000 : ℝ)

private theorem check408 : claim408 := by
  unfold claim408
  norm_num

def claim409 : Prop :=
  (120090062585071/500000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (746738101374867/1000000000000 : ℝ)

private theorem check409 : claim409 := by
  unfold claim409
  norm_num

def claim410 : Prop :=
  (97314957055407/500000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (163582534478863/250000000000 : ℝ)

private theorem check410 : claim410 := by
  unfold claim410
  norm_num

def claim411 : Prop :=
  (-531806165257761/1000000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (1157148654104329/1000000000000 : ℝ)

private theorem check411 : claim411 := by
  unfold claim411
  norm_num

def claim412 : Prop :=
  (442541225788109/1000000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (865047678735753/1000000000000 : ℝ)

private theorem check412 : claim412 := by
  unfold claim412
  norm_num

def claim413 : Prop :=
  (5208390642753/15625000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (718863391781623/1000000000000 : ℝ)

private theorem check413 : claim413 := by
  unfold claim413
  norm_num

def claim414 : Prop :=
  (374342967291369/1000000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (791425147129707/1000000000000 : ℝ)

private theorem check414 : claim414 := by
  unfold claim414
  norm_num

def claim415 : Prop :=
  (71868993601291/200000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (694146325284883/1000000000000 : ℝ)

private theorem check415 : claim415 := by
  unfold claim415
  norm_num

def claim416 : Prop :=
  (205796971417357/500000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (768863271999969/1000000000000 : ℝ)

private theorem check416 : claim416 := by
  unfold claim416
  norm_num

def claim417 : Prop :=
  (179271161811333/500000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (693988898828229/1000000000000 : ℝ)

private theorem check417 : claim417 := by
  unfold claim417
  norm_num

def claim418 : Prop :=
  (6882648731633/250000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (48500405980809/50000000000 : ℝ)

private theorem check418 : claim418 := by
  unfold claim418
  norm_num

def claim419 : Prop :=
  (330319268377221/1000000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (352100936460023/500000000000 : ℝ)

private theorem check419 : claim419 := by
  unfold claim419
  norm_num

def claim420 : Prop :=
  (4907303312287/12500000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (159415147274147/200000000000 : ℝ)

private theorem check420 : claim420 := by
  unfold claim420
  norm_num

def claim421 : Prop :=
  (177397763689623/500000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (368304655488237/500000000000 : ℝ)

private theorem check421 : claim421 := by
  unfold claim421
  norm_num

def claim422 : Prop :=
  (378549906028397/1000000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (731859331372761/1000000000000 : ℝ)

private theorem check422 : claim422 := by
  unfold claim422
  norm_num

def claim423 : Prop :=
  (268897969372301/1000000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (87374606502739/125000000000 : ℝ)

private theorem check423 : claim423 := by
  unfold claim423
  norm_num

def claim424 : Prop :=
  (511511164205951/1000000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (375557708386059/500000000000 : ℝ)

private theorem check424 : claim424 := by
  unfold claim424
  norm_num

def claim425 : Prop :=
  (484535176778603/1000000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (703379804452641/1000000000000 : ℝ)

private theorem check425 : claim425 := by
  unfold claim425
  norm_num

def claim426 : Prop :=
  (80090489229563/500000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (449111073343349/500000000000 : ℝ)

private theorem check426 : claim426 := by
  unfold claim426
  norm_num

def claim427 : Prop :=
  (7130345823331/15625000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (29279096123067/40000000000 : ℝ)

private theorem check427 : claim427 := by
  unfold claim427
  norm_num

def claim428 : Prop :=
  (11345786427079/25000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (655119329055823/1000000000000 : ℝ)

private theorem check428 : claim428 := by
  unfold claim428
  norm_num

def claim429 : Prop :=
  (122843084765577/250000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (345318581747953/500000000000 : ℝ)

private theorem check429 : claim429 := by
  unfold claim429
  norm_num

def claim430 : Prop :=
  (61159701187799/125000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (690754758258829/1000000000000 : ℝ)

private theorem check430 : claim430 := by
  unfold claim430
  norm_num

def claim431 : Prop :=
  (233784245132657/500000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (21096238552357/31250000000 : ℝ)

private theorem check431 : claim431 := by
  unfold claim431
  norm_num

def claim432 : Prop :=
  (458646655681909/1000000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (661114919958573/1000000000000 : ℝ)

private theorem check432 : claim432 := by
  unfold claim432
  norm_num

def claim433 : Prop :=
  (461304529965059/1000000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (690387062540971/1000000000000 : ℝ)

private theorem check433 : claim433 := by
  unfold claim433
  norm_num

def claim434 : Prop :=
  (446889758547457/1000000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (66137735333659/100000000000 : ℝ)

private theorem check434 : claim434 := by
  unfold claim434
  norm_num

def claim435 : Prop :=
  (17437731333723/40000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (674307857923071/1000000000000 : ℝ)

private theorem check435 : claim435 := by
  unfold claim435
  norm_num

def claim436 : Prop :=
  (118350326482389/250000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (85065431830341/125000000000 : ℝ)

private theorem check436 : claim436 := by
  unfold claim436
  norm_num

def claim437 : Prop :=
  (445580920649213/1000000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (325896101808031/500000000000 : ℝ)

private theorem check437 : claim437 := by
  unfold claim437
  norm_num

def claim438 : Prop :=
  (107394629405637/250000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (373711472837677/500000000000 : ℝ)

private theorem check438 : claim438 := by
  unfold claim438
  norm_num

def claim439 : Prop :=
  (5168863521023/12500000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (707498005199507/1000000000000 : ℝ)

private theorem check439 : claim439 := by
  unfold claim439
  norm_num

def claim440 : Prop :=
  (47853478400749/125000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (341145778433387/500000000000 : ℝ)

private theorem check440 : claim440 := by
  unfold claim440
  norm_num

def claim441 : Prop :=
  (424544428873259/1000000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (21010106134633/31250000000 : ℝ)

private theorem check441 : claim441 := by
  unfold claim441
  norm_num

def claim442 : Prop :=
  (211468275157371/500000000000 : ℝ) ≤ (1159668945089493/2000000000000 : ℝ) ∧ (1159668945089493/2000000000000 : ℝ) ≤ (83931426583977/125000000000 : ℝ)

private theorem check442 : claim442 := by
  unfold claim442
  norm_num

def claim443 : Prop :=
  (20268754696504743284570721435954803/5303116843975680000000000000000000 : ℝ)*(60355749/1000000 : ℝ)+(1/2000 : ℝ) = (64287241390904743284570721435954803/87864320000000000000000000000000 : ℝ)-(250491/500 : ℝ)

private theorem check443 : claim443 := by
  unfold claim443
  norm_num

def claim444 : Prop :=
  ∀ x : ℝ, (64287241390904743284570721435954803/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (64310917509481118767269278564045197/87864320000000000000000000000000 : ℝ) → |x-(250491/500 : ℝ)| ≤ (2 : ℝ)*(60355749/1000000 : ℝ)+(1/2000 : ℝ) → False

private theorem check444 : claim444 := by
  unfold claim444
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim445 : Prop :=
  ∀ t z : ℝ, (1646 : ℝ) ≤ t → t ≤ (1647 : ℝ) → |z| ≤ (2026388413/250000000 : ℝ) → |(5417/10 : ℝ)+(3/25 : ℝ)*t+z-(250491/500 : ℝ)| ≤ (2 : ℝ)*(60355749/1000000 : ℝ)+(1/2000 : ℝ) → False

private theorem check445 : claim445 := by
  unfold claim445
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim446 : Prop :=
  (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)

private theorem check446 : claim446 := by
  unfold claim446
  norm_num

def claim447 : Prop :=
  ∀ x : ℝ, (-428995193144699239589278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-401245762388115224410721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (440790489/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (690819511/1000000 : ℝ)

private theorem check447 : claim447 := by
  unfold claim447
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim448 : Prop :=
  ∀ x : ℝ, (-455757820638475295909278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-428995092495774370650721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (101612387/200000 : ℝ) ≤ x+d ∧ x+d ≤ (133135213/200000 : ℝ)

private theorem check448 : claim448 := by
  unfold claim448
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim449 : Prop :=
  ∀ x : ℝ, (-506079159367129898149278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-481472090048691490650721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (259330119/500000 : ℝ) ≤ x+d ∧ x+d ≤ (309903881/500000 : ℝ)

private theorem check449 : claim449 := by
  unfold claim449
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim450 : Prop :=
  ∀ x : ℝ, (-529522129891312641189278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-506079058718205029210721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (132894241/250000 : ℝ) ≤ x+d ∧ x+d ≤ (156013259/250000 : ℝ)

private theorem check450 : claim450 := by
  unfold claim450
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim451 : Prop :=
  ∀ x : ℝ, (-551747182646189031589278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-529522029242475636570721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (498293597/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (601092403/1000000 : ℝ)

private theorem check451 : claim451 := by
  unfold claim451
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim452 : Prop :=
  ∀ x : ℝ, (-572703199302251239589278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-551747081997352026970721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (132540339/250000 : ℝ) ≤ x+d ∧ x+d ≤ (156950661/250000 : ℝ)

private theorem check452 : claim452 := by
  unfold claim452
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim453 : Prop :=
  ∀ x : ℝ, (-592341980366095478949278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-572703098653326370650721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (235842633/500000 : ℝ) ≤ x+d ∧ x+d ≤ (344211367/500000 : ℝ)

private theorem check453 : claim453 := by
  unfold claim453
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim454 : Prop :=
  ∀ x : ℝ, (-610618356018450028709278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-592341879717170610010721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (129526031/250000 : ℝ) ≤ x+d ∧ x+d ≤ (161847469/250000 : ℝ)

private theorem check454 : claim454 := by
  unfold claim454
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim455 : Prop :=
  ∀ x : ℝ, (-627490290004244286629278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-610618255369613024090721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (528723509/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (633370491/1000000 : ℝ)

private theorem check455 : claim455 := by
  unfold claim455
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim456 : Prop :=
  ∀ x : ℝ, (-642918976371137224869278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-627490189355407282010721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (260433329/500000 : ℝ) ≤ x+d ∧ x+d ≤ (308968671/500000 : ℝ)

private theorem check456 : claim456 := by
  unfold claim456
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim457 : Prop :=
  ∀ x : ℝ, (-656868928521675132069278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-642918875722300220250721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (525095589/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (618472411/1000000 : ℝ)

private theorem check457 : claim457 := by
  unfold claim457
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim458 : Prop :=
  ∀ x : ℝ, (-689542967364306663589278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-680207663408108445530721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (470116377/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (611041623/1000000 : ℝ)

private theorem check458 : claim458 := by
  unfold claim458
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim459 : Prop :=
  ∀ x : ℝ, (-697292199857310250149278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-689542866715469658970721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (7541379/15625 : ℝ) ≤ x+d ∧ x+d ≤ (9485996/15625 : ℝ)

private theorem check459 : claim459 := by
  unfold claim459
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim460 : Prop :=
  ∀ x : ℝ, (-703437638070614565029278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-697292099208385381210721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (252087397/500000 : ℝ) ≤ x+d ∧ x+d ≤ (309997603/500000 : ℝ)

private theorem check460 : claim460 := by
  unfold claim460
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim461 : Prop :=
  ∀ x : ℝ, (-707965147338013820069278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-703437537421777560410721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (256067287/500000 : ℝ) ≤ x+d ∧ x+d ≤ (306183713/500000 : ℝ)

private theorem check461 : claim461 := by
  unfold claim461
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim462 : Prop :=
  ∀ x : ℝ, (-712128470392555178149278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-710864213515101039450721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (521503769/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (625904231/1000000 : ℝ)

private theorem check462 : claim462 := by
  unfold claim462
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim463 : Prop :=
  ∀ x : ℝ, (-712188974671472789669278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-711754607770620199770721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (9689067/200000 : ℝ) ≤ x+d ∧ x+d ≤ (193375733/200000 : ℝ)

private theorem check463 : claim463 := by
  unfold claim463
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim464 : Prop :=
  ∀ x : ℝ, (-711754708419457204389278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-709743787243707641690721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (23340981/50000 : ℝ) ≤ x+d ∧ x+d ≤ (31646419/50000 : ℝ)

private theorem check464 : claim464 := by
  unfold claim464
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim465 : Prop :=
  ∀ x : ℝ, (-706100633842976753829278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-700833225189044873050721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (62505683/125000 : ℝ) ≤ x+d ∧ x+d ≤ (75017567/125000 : ℝ)

private theorem check465 : claim465 := by
  unfold claim465
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim466 : Prop :=
  ∀ x : ℝ, (-700833325837881877669278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-693953978177186569050721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (497318279/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (600501721/1000000 : ℝ)

private theorem check466 : claim466 := by
  unfold claim466
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim467 : Prop :=
  ∀ x : ℝ, (-693954078826023573669278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-685478614694843252570721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (381995423/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (697476577/1000000 : ℝ)

private theorem check467 : claim467 := by
  unfold claim467
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim468 : Prop :=
  ∀ x : ℝ, (-685478715343680257189278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-675426628221554220890721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (241139487/500000 : ℝ) ≤ x+d ∧ x+d ≤ (298243513/500000 : ℝ)

private theorem check468 : claim468 := by
  unfold claim468
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim469 : Prop :=
  ∀ x : ℝ, (-675426728870479089829278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-663821138846331846490721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (426156331/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (554415669/1000000 : ℝ)

private theorem check469 : claim469 := by
  unfold claim469
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim470 : Prop :=
  ∀ x : ℝ, (-663821239495256715429278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-650688839318881232730721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (440625751/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (561338249/1000000 : ℝ)

private theorem check470 : claim470 := by
  unfold claim470
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim471 : Prop :=
  ∀ x : ℝ, (-650688939967718237349278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-636059934597893682010721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (17451579/50000 : ℝ) ≤ x+d ∧ x+d ≤ (35442621/50000 : ℝ)

private theorem check471 : claim471 := by
  unfold claim471
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim472 : Prop :=
  ∀ x : ℝ, (-359201372101053405349278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-329303556845744244570721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (454265231/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (820286769/1000000 : ℝ)

private theorem check472 : claim472 := by
  unfold claim472
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim473 : Prop :=
  ∀ x : ℝ, (-329303657494581249189278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-298648433369310089050721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (521136637/1000000 : ℝ) ≤ x+d ∧ x+d ≤ (659235363/1000000 : ℝ)

private theorem check473 : claim473 := by
  unfold claim473
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim474 : Prop :=
  ∀ x : ℝ, (-298648534018147093669278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-267306408891457888090721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (102207167/200000 : ℝ) ≤ x+d ∧ x+d ≤ (122704433/200000 : ℝ)

private theorem check474 : claim474 := by
  unfold claim474
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim475 : Prop :=
  ∀ x : ℝ, (-267306509540294892709278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-235349570947563564890721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ) → (104313893/200000 : ℝ) ≤ x+d ∧ x+d ≤ (122608107/200000 : ℝ)

private theorem check475 : claim475 := by
  unfold claim475
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (47236170599415792641189278564045197/87864320000000000000000000000000 : ℝ) ≤ (49377176892876411846490721435954803/87864320000000000000000000000000 : ℝ)) (by norm_num)

def claim476 : Prop :=
  (160171565229563/500000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (410357997343349/500000000000 : ℝ)

private theorem check476 : claim476 := by
  unfold claim476
  norm_num

def claim477 : Prop :=
  (6783403792081/15625000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (29986787723067/40000000000 : ℝ)

private theorem check477 : claim477 := by
  unfold claim477
  norm_num

def claim478 : Prop :=
  (118391674765577/250000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (338070401747953/500000000000 : ℝ)

private theorem check478 : claim478 := by
  unfold claim478
  norm_num

def claim479 : Prop :=
  (61387400937799/125000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (676317160258829/1000000000000 : ℝ)

private theorem check479 : claim479 := by
  unfold claim479
  norm_num

def claim480 : Prop :=
  (226460641132657/500000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (20586588802357/31250000000 : ℝ)

private theorem check480 : claim480 := by
  unfold claim480
  norm_num

def claim481 : Prop :=
  (487620747681909/1000000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (683140827958573/1000000000000 : ℝ)

private theorem check481 : claim481 := by
  unfold claim481
  norm_num

def claim482 : Prop :=
  (369835071965059/1000000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (803532520540971/1000000000000 : ℝ)

private theorem check482 : claim482 := by
  unfold claim482
  norm_num

def claim483 : Prop :=
  (460203300547457/1000000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (71898181133659/100000000000 : ℝ)

private theorem check483 : claim483 := by
  unfold claim483
  norm_num

def claim484 : Prop :=
  (19334003093723/40000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (692835063923071/1000000000000 : ℝ)

private theorem check484 : claim484 := by
  unfold claim484
  norm_num

def claim485 : Prop :=
  (119868349482389/250000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (84223670330341/125000000000 : ℝ)

private theorem check485 : claim485 := by
  unfold claim485
  norm_num

def claim486 : Prop :=
  (485724856649213/1000000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (336318133808031/500000000000 : ℝ)

private theorem check486 : claim486 := by
  unfold claim486
  norm_num

def claim487 : Prop :=
  (50924477900749/125000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (344675780433387/500000000000 : ℝ)

private theorem check487 : claim487 := by
  unfold claim487
  norm_num

def claim488 : Prop :=
  (428268826873259/1000000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (21164593697133/31250000000 : ℝ)

private theorem check488 : claim488 := by
  unfold claim488
  norm_num

def claim489 : Prop :=
  (227100549157371/500000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (85738858083977/125000000000 : ℝ)

private theorem check489 : claim489 := by
  unfold claim489
  norm_num

def claim490 : Prop :=
  (470024600678301/1000000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (670540833088213/1000000000000 : ℝ)

private theorem check490 : claim490 := by
  unfold claim490
  norm_num

def claim491 : Prop :=
  (477394515046023/1000000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (686208826634281/1000000000000 : ℝ)

private theorem check491 : claim491 := by
  unfold claim491
  norm_num

def claim492 : Prop :=
  (-402670219213051/1000000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (1434199694634281/1000000000000 : ℝ)

private theorem check492 : claim492 := by
  unfold claim492
  norm_num

def claim493 : Prop :=
  (391843465268381/1000000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (45255179423779/62500000000 : ℝ)

private theorem check493 : claim493 := by
  unfold claim493
  norm_num

def claim494 : Prop :=
  (228987370260689/500000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (131644766543381/200000000000 : ℝ)

private theorem check494 : claim494 := by
  unfold claim494
  norm_num

def claim495 : Prop :=
  (453625076544803/1000000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (660069254514893/1000000000000 : ℝ)

private theorem check495 : claim495 := by
  unfold claim495
  norm_num

def claim496 : Prop :=
  (7251778277277/31250000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (431557336269159/500000000000 : ℝ)

private theorem check496 : claim496 := by
  unfold claim496
  norm_num

def claim497 : Prop :=
  (432862603364441/1000000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (661392110866379/1000000000000 : ℝ)

private theorem check497 : claim497 := by
  unfold claim497
  norm_num

def claim498 : Prop :=
  (369582233153521/1000000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (125246398671591/200000000000 : ℝ)

private theorem check498 : claim498 := by
  unfold claim498
  norm_num

def claim499 : Prop :=
  (193837806017601/500000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (125849813829407/200000000000 : ℝ)

private theorem check499 : claim499 := by
  unfold claim499
  norm_num

def claim500 : Prop :=
  (176360775777681/1000000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (896167950028717/1000000000000 : ℝ)

private theorem check500 : claim500 := by
  unfold claim500
  norm_num

def claim501 : Prop :=
  (137501413487357/500000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (1007385174361741/1000000000000 : ℝ)

private theorem check501 : claim501 := by
  unfold claim501
  norm_num

def claim502 : Prop :=
  (113871686842857/250000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (732032090968229/1000000000000 : ℝ)

private theorem check502 : claim502 := by
  unfold claim502
  norm_num

def claim503 : Prop :=
  (2314177170107/5000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (668163803364943/1000000000000 : ℝ)

private theorem check503 : claim503 := by
  unfold claim503
  norm_num

def claim504 : Prop :=
  (478512987366141/1000000000000 : ℝ) ≤ (1117331200860347/2000000000000 : ℝ) ∧ (1117331200860347/2000000000000 : ℝ) ≤ (132363566802983/200000000000 : ℝ)

private theorem check504 : claim504 := by
  unfold claim504
  norm_num

theorem constraints : ((((((((claim0 ∧ (claim1 ∧ claim2)) ∧ ((claim3 ∧ claim4) ∧ (claim5 ∧ claim6))) ∧ (((claim7 ∧ claim8) ∧ (claim9 ∧ claim10)) ∧ ((claim11 ∧ claim12) ∧ (claim13 ∧ claim14)))) ∧ ((((claim15 ∧ claim16) ∧ (claim17 ∧ claim18)) ∧ ((claim19 ∧ claim20) ∧ (claim21 ∧ claim22))) ∧ (((claim23 ∧ claim24) ∧ (claim25 ∧ claim26)) ∧ ((claim27 ∧ claim28) ∧ (claim29 ∧ claim30))))) ∧ (((((claim31 ∧ claim32) ∧ (claim33 ∧ claim34)) ∧ ((claim35 ∧ claim36) ∧ (claim37 ∧ claim38))) ∧ (((claim39 ∧ claim40) ∧ (claim41 ∧ claim42)) ∧ ((claim43 ∧ claim44) ∧ (claim45 ∧ claim46)))) ∧ ((((claim47 ∧ claim48) ∧ (claim49 ∧ claim50)) ∧ ((claim51 ∧ claim52) ∧ (claim53 ∧ claim54))) ∧ (((claim55 ∧ claim56) ∧ (claim57 ∧ claim58)) ∧ ((claim59 ∧ claim60) ∧ (claim61 ∧ claim62)))))) ∧ (((((claim63 ∧ (claim64 ∧ claim65)) ∧ ((claim66 ∧ claim67) ∧ (claim68 ∧ claim69))) ∧ (((claim70 ∧ claim71) ∧ (claim72 ∧ claim73)) ∧ ((claim74 ∧ claim75) ∧ (claim76 ∧ claim77)))) ∧ ((((claim78 ∧ claim79) ∧ (claim80 ∧ claim81)) ∧ ((claim82 ∧ claim83) ∧ (claim84 ∧ claim85))) ∧ (((claim86 ∧ claim87) ∧ (claim88 ∧ claim89)) ∧ ((claim90 ∧ claim91) ∧ (claim92 ∧ claim93))))) ∧ (((((claim94 ∧ claim95) ∧ (claim96 ∧ claim97)) ∧ ((claim98 ∧ claim99) ∧ (claim100 ∧ claim101))) ∧ (((claim102 ∧ claim103) ∧ (claim104 ∧ claim105)) ∧ ((claim106 ∧ claim107) ∧ (claim108 ∧ claim109)))) ∧ ((((claim110 ∧ claim111) ∧ (claim112 ∧ claim113)) ∧ ((claim114 ∧ claim115) ∧ (claim116 ∧ claim117))) ∧ (((claim118 ∧ claim119) ∧ (claim120 ∧ claim121)) ∧ ((claim122 ∧ claim123) ∧ (claim124 ∧ claim125))))))) ∧ ((((((claim126 ∧ (claim127 ∧ claim128)) ∧ ((claim129 ∧ claim130) ∧ (claim131 ∧ claim132))) ∧ (((claim133 ∧ claim134) ∧ (claim135 ∧ claim136)) ∧ ((claim137 ∧ claim138) ∧ (claim139 ∧ claim140)))) ∧ ((((claim141 ∧ claim142) ∧ (claim143 ∧ claim144)) ∧ ((claim145 ∧ claim146) ∧ (claim147 ∧ claim148))) ∧ (((claim149 ∧ claim150) ∧ (claim151 ∧ claim152)) ∧ ((claim153 ∧ claim154) ∧ (claim155 ∧ claim156))))) ∧ (((((claim157 ∧ claim158) ∧ (claim159 ∧ claim160)) ∧ ((claim161 ∧ claim162) ∧ (claim163 ∧ claim164))) ∧ (((claim165 ∧ claim166) ∧ (claim167 ∧ claim168)) ∧ ((claim169 ∧ claim170) ∧ (claim171 ∧ claim172)))) ∧ ((((claim173 ∧ claim174) ∧ (claim175 ∧ claim176)) ∧ ((claim177 ∧ claim178) ∧ (claim179 ∧ claim180))) ∧ (((claim181 ∧ claim182) ∧ (claim183 ∧ claim184)) ∧ ((claim185 ∧ claim186) ∧ (claim187 ∧ claim188)))))) ∧ (((((claim189 ∧ (claim190 ∧ claim191)) ∧ ((claim192 ∧ claim193) ∧ (claim194 ∧ claim195))) ∧ (((claim196 ∧ claim197) ∧ (claim198 ∧ claim199)) ∧ ((claim200 ∧ claim201) ∧ (claim202 ∧ claim203)))) ∧ ((((claim204 ∧ claim205) ∧ (claim206 ∧ claim207)) ∧ ((claim208 ∧ claim209) ∧ (claim210 ∧ claim211))) ∧ (((claim212 ∧ claim213) ∧ (claim214 ∧ claim215)) ∧ ((claim216 ∧ claim217) ∧ (claim218 ∧ claim219))))) ∧ (((((claim220 ∧ claim221) ∧ (claim222 ∧ claim223)) ∧ ((claim224 ∧ claim225) ∧ (claim226 ∧ claim227))) ∧ (((claim228 ∧ claim229) ∧ (claim230 ∧ claim231)) ∧ ((claim232 ∧ claim233) ∧ (claim234 ∧ claim235)))) ∧ ((((claim236 ∧ claim237) ∧ (claim238 ∧ claim239)) ∧ ((claim240 ∧ claim241) ∧ (claim242 ∧ claim243))) ∧ (((claim244 ∧ claim245) ∧ (claim246 ∧ claim247)) ∧ ((claim248 ∧ claim249) ∧ (claim250 ∧ claim251)))))))) ∧ (((((((claim252 ∧ (claim253 ∧ claim254)) ∧ ((claim255 ∧ claim256) ∧ (claim257 ∧ claim258))) ∧ (((claim259 ∧ claim260) ∧ (claim261 ∧ claim262)) ∧ ((claim263 ∧ claim264) ∧ (claim265 ∧ claim266)))) ∧ ((((claim267 ∧ claim268) ∧ (claim269 ∧ claim270)) ∧ ((claim271 ∧ claim272) ∧ (claim273 ∧ claim274))) ∧ (((claim275 ∧ claim276) ∧ (claim277 ∧ claim278)) ∧ ((claim279 ∧ claim280) ∧ (claim281 ∧ claim282))))) ∧ (((((claim283 ∧ claim284) ∧ (claim285 ∧ claim286)) ∧ ((claim287 ∧ claim288) ∧ (claim289 ∧ claim290))) ∧ (((claim291 ∧ claim292) ∧ (claim293 ∧ claim294)) ∧ ((claim295 ∧ claim296) ∧ (claim297 ∧ claim298)))) ∧ ((((claim299 ∧ claim300) ∧ (claim301 ∧ claim302)) ∧ ((claim303 ∧ claim304) ∧ (claim305 ∧ claim306))) ∧ (((claim307 ∧ claim308) ∧ (claim309 ∧ claim310)) ∧ ((claim311 ∧ claim312) ∧ (claim313 ∧ claim314)))))) ∧ (((((claim315 ∧ (claim316 ∧ claim317)) ∧ ((claim318 ∧ claim319) ∧ (claim320 ∧ claim321))) ∧ (((claim322 ∧ claim323) ∧ (claim324 ∧ claim325)) ∧ ((claim326 ∧ claim327) ∧ (claim328 ∧ claim329)))) ∧ ((((claim330 ∧ claim331) ∧ (claim332 ∧ claim333)) ∧ ((claim334 ∧ claim335) ∧ (claim336 ∧ claim337))) ∧ (((claim338 ∧ claim339) ∧ (claim340 ∧ claim341)) ∧ ((claim342 ∧ claim343) ∧ (claim344 ∧ claim345))))) ∧ (((((claim346 ∧ claim347) ∧ (claim348 ∧ claim349)) ∧ ((claim350 ∧ claim351) ∧ (claim352 ∧ claim353))) ∧ (((claim354 ∧ claim355) ∧ (claim356 ∧ claim357)) ∧ ((claim358 ∧ claim359) ∧ (claim360 ∧ claim361)))) ∧ ((((claim362 ∧ claim363) ∧ (claim364 ∧ claim365)) ∧ ((claim366 ∧ claim367) ∧ (claim368 ∧ claim369))) ∧ (((claim370 ∧ claim371) ∧ (claim372 ∧ claim373)) ∧ ((claim374 ∧ claim375) ∧ (claim376 ∧ claim377))))))) ∧ ((((((claim378 ∧ (claim379 ∧ claim380)) ∧ ((claim381 ∧ claim382) ∧ (claim383 ∧ claim384))) ∧ (((claim385 ∧ claim386) ∧ (claim387 ∧ claim388)) ∧ ((claim389 ∧ claim390) ∧ (claim391 ∧ claim392)))) ∧ ((((claim393 ∧ claim394) ∧ (claim395 ∧ claim396)) ∧ ((claim397 ∧ claim398) ∧ (claim399 ∧ claim400))) ∧ (((claim401 ∧ claim402) ∧ (claim403 ∧ claim404)) ∧ ((claim405 ∧ claim406) ∧ (claim407 ∧ claim408))))) ∧ (((((claim409 ∧ claim410) ∧ (claim411 ∧ claim412)) ∧ ((claim413 ∧ claim414) ∧ (claim415 ∧ claim416))) ∧ (((claim417 ∧ claim418) ∧ (claim419 ∧ claim420)) ∧ ((claim421 ∧ claim422) ∧ (claim423 ∧ claim424)))) ∧ ((((claim425 ∧ claim426) ∧ (claim427 ∧ claim428)) ∧ ((claim429 ∧ claim430) ∧ (claim431 ∧ claim432))) ∧ (((claim433 ∧ claim434) ∧ (claim435 ∧ claim436)) ∧ ((claim437 ∧ claim438) ∧ (claim439 ∧ claim440)))))) ∧ ((((((claim441 ∧ claim442) ∧ (claim443 ∧ claim444)) ∧ ((claim445 ∧ claim446) ∧ (claim447 ∧ claim448))) ∧ (((claim449 ∧ claim450) ∧ (claim451 ∧ claim452)) ∧ ((claim453 ∧ claim454) ∧ (claim455 ∧ claim456)))) ∧ ((((claim457 ∧ claim458) ∧ (claim459 ∧ claim460)) ∧ ((claim461 ∧ claim462) ∧ (claim463 ∧ claim464))) ∧ (((claim465 ∧ claim466) ∧ (claim467 ∧ claim468)) ∧ ((claim469 ∧ claim470) ∧ (claim471 ∧ claim472))))) ∧ (((((claim473 ∧ claim474) ∧ (claim475 ∧ claim476)) ∧ ((claim477 ∧ claim478) ∧ (claim479 ∧ claim480))) ∧ (((claim481 ∧ claim482) ∧ (claim483 ∧ claim484)) ∧ ((claim485 ∧ claim486) ∧ (claim487 ∧ claim488)))) ∧ ((((claim489 ∧ claim490) ∧ (claim491 ∧ claim492)) ∧ ((claim493 ∧ claim494) ∧ (claim495 ∧ claim496))) ∧ (((claim497 ∧ claim498) ∧ (claim499 ∧ claim500)) ∧ ((claim501 ∧ claim502) ∧ (claim503 ∧ claim504))))))))) :=
  ⟨⟨⟨⟨⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨⟨check3, check4⟩, ⟨check5, check6⟩⟩⟩, ⟨⟨⟨check7, check8⟩, ⟨check9, check10⟩⟩, ⟨⟨check11, check12⟩, ⟨check13, check14⟩⟩⟩⟩, ⟨⟨⟨⟨check15, check16⟩, ⟨check17, check18⟩⟩, ⟨⟨check19, check20⟩, ⟨check21, check22⟩⟩⟩, ⟨⟨⟨check23, check24⟩, ⟨check25, check26⟩⟩, ⟨⟨check27, check28⟩, ⟨check29, check30⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check31, check32⟩, ⟨check33, check34⟩⟩, ⟨⟨check35, check36⟩, ⟨check37, check38⟩⟩⟩, ⟨⟨⟨check39, check40⟩, ⟨check41, check42⟩⟩, ⟨⟨check43, check44⟩, ⟨check45, check46⟩⟩⟩⟩, ⟨⟨⟨⟨check47, check48⟩, ⟨check49, check50⟩⟩, ⟨⟨check51, check52⟩, ⟨check53, check54⟩⟩⟩, ⟨⟨⟨check55, check56⟩, ⟨check57, check58⟩⟩, ⟨⟨check59, check60⟩, ⟨check61, check62⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check63, ⟨check64, check65⟩⟩, ⟨⟨check66, check67⟩, ⟨check68, check69⟩⟩⟩, ⟨⟨⟨check70, check71⟩, ⟨check72, check73⟩⟩, ⟨⟨check74, check75⟩, ⟨check76, check77⟩⟩⟩⟩, ⟨⟨⟨⟨check78, check79⟩, ⟨check80, check81⟩⟩, ⟨⟨check82, check83⟩, ⟨check84, check85⟩⟩⟩, ⟨⟨⟨check86, check87⟩, ⟨check88, check89⟩⟩, ⟨⟨check90, check91⟩, ⟨check92, check93⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check94, check95⟩, ⟨check96, check97⟩⟩, ⟨⟨check98, check99⟩, ⟨check100, check101⟩⟩⟩, ⟨⟨⟨check102, check103⟩, ⟨check104, check105⟩⟩, ⟨⟨check106, check107⟩, ⟨check108, check109⟩⟩⟩⟩, ⟨⟨⟨⟨check110, check111⟩, ⟨check112, check113⟩⟩, ⟨⟨check114, check115⟩, ⟨check116, check117⟩⟩⟩, ⟨⟨⟨check118, check119⟩, ⟨check120, check121⟩⟩, ⟨⟨check122, check123⟩, ⟨check124, check125⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨check126, ⟨check127, check128⟩⟩, ⟨⟨check129, check130⟩, ⟨check131, check132⟩⟩⟩, ⟨⟨⟨check133, check134⟩, ⟨check135, check136⟩⟩, ⟨⟨check137, check138⟩, ⟨check139, check140⟩⟩⟩⟩, ⟨⟨⟨⟨check141, check142⟩, ⟨check143, check144⟩⟩, ⟨⟨check145, check146⟩, ⟨check147, check148⟩⟩⟩, ⟨⟨⟨check149, check150⟩, ⟨check151, check152⟩⟩, ⟨⟨check153, check154⟩, ⟨check155, check156⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check157, check158⟩, ⟨check159, check160⟩⟩, ⟨⟨check161, check162⟩, ⟨check163, check164⟩⟩⟩, ⟨⟨⟨check165, check166⟩, ⟨check167, check168⟩⟩, ⟨⟨check169, check170⟩, ⟨check171, check172⟩⟩⟩⟩, ⟨⟨⟨⟨check173, check174⟩, ⟨check175, check176⟩⟩, ⟨⟨check177, check178⟩, ⟨check179, check180⟩⟩⟩, ⟨⟨⟨check181, check182⟩, ⟨check183, check184⟩⟩, ⟨⟨check185, check186⟩, ⟨check187, check188⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check189, ⟨check190, check191⟩⟩, ⟨⟨check192, check193⟩, ⟨check194, check195⟩⟩⟩, ⟨⟨⟨check196, check197⟩, ⟨check198, check199⟩⟩, ⟨⟨check200, check201⟩, ⟨check202, check203⟩⟩⟩⟩, ⟨⟨⟨⟨check204, check205⟩, ⟨check206, check207⟩⟩, ⟨⟨check208, check209⟩, ⟨check210, check211⟩⟩⟩, ⟨⟨⟨check212, check213⟩, ⟨check214, check215⟩⟩, ⟨⟨check216, check217⟩, ⟨check218, check219⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check220, check221⟩, ⟨check222, check223⟩⟩, ⟨⟨check224, check225⟩, ⟨check226, check227⟩⟩⟩, ⟨⟨⟨check228, check229⟩, ⟨check230, check231⟩⟩, ⟨⟨check232, check233⟩, ⟨check234, check235⟩⟩⟩⟩, ⟨⟨⟨⟨check236, check237⟩, ⟨check238, check239⟩⟩, ⟨⟨check240, check241⟩, ⟨check242, check243⟩⟩⟩, ⟨⟨⟨check244, check245⟩, ⟨check246, check247⟩⟩, ⟨⟨check248, check249⟩, ⟨check250, check251⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨check252, ⟨check253, check254⟩⟩, ⟨⟨check255, check256⟩, ⟨check257, check258⟩⟩⟩, ⟨⟨⟨check259, check260⟩, ⟨check261, check262⟩⟩, ⟨⟨check263, check264⟩, ⟨check265, check266⟩⟩⟩⟩, ⟨⟨⟨⟨check267, check268⟩, ⟨check269, check270⟩⟩, ⟨⟨check271, check272⟩, ⟨check273, check274⟩⟩⟩, ⟨⟨⟨check275, check276⟩, ⟨check277, check278⟩⟩, ⟨⟨check279, check280⟩, ⟨check281, check282⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check283, check284⟩, ⟨check285, check286⟩⟩, ⟨⟨check287, check288⟩, ⟨check289, check290⟩⟩⟩, ⟨⟨⟨check291, check292⟩, ⟨check293, check294⟩⟩, ⟨⟨check295, check296⟩, ⟨check297, check298⟩⟩⟩⟩, ⟨⟨⟨⟨check299, check300⟩, ⟨check301, check302⟩⟩, ⟨⟨check303, check304⟩, ⟨check305, check306⟩⟩⟩, ⟨⟨⟨check307, check308⟩, ⟨check309, check310⟩⟩, ⟨⟨check311, check312⟩, ⟨check313, check314⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check315, ⟨check316, check317⟩⟩, ⟨⟨check318, check319⟩, ⟨check320, check321⟩⟩⟩, ⟨⟨⟨check322, check323⟩, ⟨check324, check325⟩⟩, ⟨⟨check326, check327⟩, ⟨check328, check329⟩⟩⟩⟩, ⟨⟨⟨⟨check330, check331⟩, ⟨check332, check333⟩⟩, ⟨⟨check334, check335⟩, ⟨check336, check337⟩⟩⟩, ⟨⟨⟨check338, check339⟩, ⟨check340, check341⟩⟩, ⟨⟨check342, check343⟩, ⟨check344, check345⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check346, check347⟩, ⟨check348, check349⟩⟩, ⟨⟨check350, check351⟩, ⟨check352, check353⟩⟩⟩, ⟨⟨⟨check354, check355⟩, ⟨check356, check357⟩⟩, ⟨⟨check358, check359⟩, ⟨check360, check361⟩⟩⟩⟩, ⟨⟨⟨⟨check362, check363⟩, ⟨check364, check365⟩⟩, ⟨⟨check366, check367⟩, ⟨check368, check369⟩⟩⟩, ⟨⟨⟨check370, check371⟩, ⟨check372, check373⟩⟩, ⟨⟨check374, check375⟩, ⟨check376, check377⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨check378, ⟨check379, check380⟩⟩, ⟨⟨check381, check382⟩, ⟨check383, check384⟩⟩⟩, ⟨⟨⟨check385, check386⟩, ⟨check387, check388⟩⟩, ⟨⟨check389, check390⟩, ⟨check391, check392⟩⟩⟩⟩, ⟨⟨⟨⟨check393, check394⟩, ⟨check395, check396⟩⟩, ⟨⟨check397, check398⟩, ⟨check399, check400⟩⟩⟩, ⟨⟨⟨check401, check402⟩, ⟨check403, check404⟩⟩, ⟨⟨check405, check406⟩, ⟨check407, check408⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check409, check410⟩, ⟨check411, check412⟩⟩, ⟨⟨check413, check414⟩, ⟨check415, check416⟩⟩⟩, ⟨⟨⟨check417, check418⟩, ⟨check419, check420⟩⟩, ⟨⟨check421, check422⟩, ⟨check423, check424⟩⟩⟩⟩, ⟨⟨⟨⟨check425, check426⟩, ⟨check427, check428⟩⟩, ⟨⟨check429, check430⟩, ⟨check431, check432⟩⟩⟩, ⟨⟨⟨check433, check434⟩, ⟨check435, check436⟩⟩, ⟨⟨check437, check438⟩, ⟨check439, check440⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨check441, check442⟩, ⟨check443, check444⟩⟩, ⟨⟨check445, check446⟩, ⟨check447, check448⟩⟩⟩, ⟨⟨⟨check449, check450⟩, ⟨check451, check452⟩⟩, ⟨⟨check453, check454⟩, ⟨check455, check456⟩⟩⟩⟩, ⟨⟨⟨⟨check457, check458⟩, ⟨check459, check460⟩⟩, ⟨⟨check461, check462⟩, ⟨check463, check464⟩⟩⟩, ⟨⟨⟨check465, check466⟩, ⟨check467, check468⟩⟩, ⟨⟨check469, check470⟩, ⟨check471, check472⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check473, check474⟩, ⟨check475, check476⟩⟩, ⟨⟨check477, check478⟩, ⟨check479, check480⟩⟩⟩, ⟨⟨⟨check481, check482⟩, ⟨check483, check484⟩⟩, ⟨⟨check485, check486⟩, ⟨check487, check488⟩⟩⟩⟩, ⟨⟨⟨⟨check489, check490⟩, ⟨check491, check492⟩⟩, ⟨⟨check493, check494⟩, ⟨check495, check496⟩⟩⟩, ⟨⟨⟨check497, check498⟩, ⟨check499, check500⟩⟩, ⟨⟨check501, check502⟩, ⟨check503, check504⟩⟩⟩⟩⟩⟩⟩⟩⟩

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
