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
  (3014578570507/208869060000 : ℝ)*(15 : ℝ)+(1/2 : ℝ) = (10958565152507/13924604000 : ℝ)-(570 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  ∀ x : ℝ, (10958565152507/13924604000 : ℝ) ≤ x ∧ x ≤ (11124207517351/13924604000 : ℝ) → |x-(570 : ℝ)| ≤ (2 : ℝ)*(15 : ℝ)+(1/2 : ℝ) → False

private theorem check2 : claim2 := by
  unfold claim2
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim3 : Prop :=
  ∀ t z : ℝ, (2519 : ℝ) ≤ t → t ≤ (2641 : ℝ) → |z| ≤ (0 : ℝ) → |(7538457635769/13924604000 : ℝ)+(612139/6278000 : ℝ)*t+z-(570 : ℝ)| ≤ (2 : ℝ)*(15 : ℝ)+(1/2 : ℝ) → False

private theorem check3 : claim3 := by
  unfold claim3
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim4 : Prop :=
  (1616483474587/346722639600 : ℝ)*(249/10 : ℝ)+(1/20 : ℝ) = (9790922252787/13924604000 : ℝ)-(587 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  ∀ x : ℝ, (9790922252787/13924604000 : ℝ) ≤ x ∧ x ≤ (134159420567/190748000 : ℝ) → |x-(587 : ℝ)| ≤ (2 : ℝ)*(249/10 : ℝ)+(1/20 : ℝ) → False

private theorem check5 : claim5 := by
  unfold claim5
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim6 : Prop :=
  ∀ t z : ℝ, (1659 : ℝ) ≤ t → t ≤ (1661 : ℝ) → |z| ≤ (0 : ℝ) → |(7538457635769/13924604000 : ℝ)+(612139/6278000 : ℝ)*t+z-(587 : ℝ)| ≤ (2 : ℝ)*(249/10 : ℝ)+(1/20 : ℝ) → False

private theorem check6 : claim6 := by
  unfold claim6
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim7 : Prop :=
  (2036055020003/112789292400 : ℝ)*(81/10 : ℝ)+(1/20 : ℝ) = (10209101337803/13924604000 : ℝ)-(5869/10 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  ∀ x : ℝ, (10209101337803/13924604000 : ℝ) ≤ x ∧ x ≤ (10234898099541/13924604000 : ℝ) → |x-(5869/10 : ℝ)| ≤ (2 : ℝ)*(81/10 : ℝ)+(1/20 : ℝ) → False

private theorem check8 : claim8 := by
  unfold claim8
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim9 : Prop :=
  ∀ t z : ℝ, (1967 : ℝ) ≤ t → t ≤ (1986 : ℝ) → |z| ≤ (0 : ℝ) → |(7538457635769/13924604000 : ℝ)+(612139/6278000 : ℝ)*t+z-(5869/10 : ℝ)| ≤ (2 : ℝ)*(81/10 : ℝ)+(1/20 : ℝ) → False

private theorem check9 : claim9 := by
  unfold claim9
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim10 : Prop :=
  (2365666384027/121144054800 : ℝ)*(87/10 : ℝ)+(1/20 : ℝ) = (10496938889827/13924604000 : ℝ)-(5839/10 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  ∀ x : ℝ, (10496938889827/13924604000 : ℝ) ≤ x ∧ x ≤ (10517304754357/13924604000 : ℝ) → |x-(5839/10 : ℝ)| ≤ (2 : ℝ)*(87/10 : ℝ)+(1/20 : ℝ) → False

private theorem check11 : claim11 := by
  unfold claim11
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim12 : Prop :=
  ∀ t z : ℝ, (2179 : ℝ) ≤ t → t ≤ (2194 : ℝ) → |z| ≤ (0 : ℝ) → |(7538457635769/13924604000 : ℝ)+(612139/6278000 : ℝ)*t+z-(5839/10 : ℝ)| ≤ (2 : ℝ)*(87/10 : ℝ)+(1/20 : ℝ) → False

private theorem check12 : claim12 := by
  unfold claim12
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim13 : Prop :=
  (825459181169/32026589200 : ℝ)*(69/10 : ℝ)+(1/20 : ℝ) = (10687020292107/13924604000 : ℝ)-(2948/5 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  ∀ x : ℝ, (10687020292107/13924604000 : ℝ) ≤ x ∧ x ≤ (10697882086523/13924604000 : ℝ) → |x-(2948/5 : ℝ)| ≤ (2 : ℝ)*(69/10 : ℝ)+(1/20 : ℝ) → False

private theorem check14 : claim14 := by
  unfold claim14
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim15 : Prop :=
  ∀ t z : ℝ, (2319 : ℝ) ≤ t → t ≤ (2327 : ℝ) → |z| ≤ (0 : ℝ) → |(7538457635769/13924604000 : ℝ)+(612139/6278000 : ℝ)*t+z-(2948/5 : ℝ)| ≤ (2 : ℝ)*(69/10 : ℝ)+(1/20 : ℝ) → False

private theorem check15 : claim15 := by
  unfold claim15
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim16 : Prop :=
  (11653/20 : ℝ) ≤ (11853/20 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (11653/20 : ℝ) ≤ d → d ≤ (11853/20 : ℝ) → (11241/20 : ℝ) ≤ x+d ∧ x+d ≤ (12239/20 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (11653/20 : ℝ) ≤ (11853/20 : ℝ)) (by norm_num)

def claim18 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (11653/20 : ℝ) ≤ d → d ≤ (11853/20 : ℝ) → (2315/4 : ℝ) ≤ x+d ∧ x+d ≤ (11901/20 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (11653/20 : ℝ) ≤ (11853/20 : ℝ)) (by norm_num)

def claim19 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (11653/20 : ℝ) ≤ d → d ≤ (11853/20 : ℝ) → (11503/20 : ℝ) ≤ x+d ∧ x+d ≤ (11853/20 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (11653/20 : ℝ) ≤ (11853/20 : ℝ)) (by norm_num)

def claim20 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (11653/20 : ℝ) ≤ d → d ≤ (11853/20 : ℝ) → (11653/20 : ℝ) ≤ x+d ∧ x+d ≤ (11931/20 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (11653/20 : ℝ) ≤ (11853/20 : ℝ)) (by norm_num)

def claim21 : Prop :=
  (10743/20 : ℝ) ≤ (11771/20 : ℝ) ∧ (11771/20 : ℝ) ≤ (12737/20 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  (11413/20 : ℝ) ≤ (11771/20 : ℝ) ∧ (11771/20 : ℝ) ≤ (12063/20 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  (11329/20 : ℝ) ≤ (11771/20 : ℝ) ∧ (11771/20 : ℝ) ≤ (12027/20 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  (2303/4 : ℝ) ≤ (11771/20 : ℝ) ∧ (11771/20 : ℝ) ≤ (12069/20 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  (382537811/193511250 : ℝ)*(15 : ℝ)+(1/2 : ℝ) = (570 : ℝ)-(3482219657/6450375 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  (1215311797/642457350 : ℝ)*(249/10 : ℝ)+(1/20 : ℝ) = (587 : ℝ)-(3482219657/6450375 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

def claim27 : Prop :=
  (1212731647/208992150 : ℝ)*(81/10 : ℝ)+(1/20 : ℝ) = (5869/10 : ℝ)-(3482219657/6450375 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  norm_num

def claim28 : Prop :=
  ∀ x : ℝ, (3482219657/6450375 : ℝ) ≤ x ∧ x ≤ (3482219657/6450375 : ℝ) → |x-(5869/10 : ℝ)| ≤ (2 : ℝ)*(81/10 : ℝ)+(1/20 : ℝ) → False

private theorem check28 : claim28 := by
  unfold claim28
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim29 : Prop :=
  ∀ t z : ℝ, (1967 : ℝ) ≤ t → t ≤ (1986 : ℝ) → |z| ≤ (0 : ℝ) → |(3482219657/6450375 : ℝ)+(0 : ℝ)*t+z-(5869/10 : ℝ)| ≤ (2 : ℝ)*(81/10 : ℝ)+(1/20 : ℝ) → False

private theorem check29 : claim29 := by
  unfold claim29
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim30 : Prop :=
  (1135327147/224473050 : ℝ)*(87/10 : ℝ)+(1/20 : ℝ) = (5839/10 : ℝ)-(3482219657/6450375 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  ∀ x : ℝ, (3482219657/6450375 : ℝ) ≤ x ∧ x ≤ (3482219657/6450375 : ℝ) → |x-(5839/10 : ℝ)| ≤ (2 : ℝ)*(87/10 : ℝ)+(1/20 : ℝ) → False

private theorem check31 : claim31 := by
  unfold claim31
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim32 : Prop :=
  ∀ t z : ℝ, (2179 : ℝ) ≤ t → t ≤ (2194 : ℝ) → |z| ≤ (0 : ℝ) → |(3482219657/6450375 : ℝ)+(0 : ℝ)*t+z-(5839/10 : ℝ)| ≤ (2 : ℝ)*(87/10 : ℝ)+(1/20 : ℝ) → False

private theorem check32 : claim32 := by
  unfold claim32
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim33 : Prop :=
  (1282395697/178030350 : ℝ)*(69/10 : ℝ)+(1/20 : ℝ) = (2948/5 : ℝ)-(3482219657/6450375 : ℝ)

private theorem check33 : claim33 := by
  unfold claim33
  norm_num

def claim34 : Prop :=
  ∀ x : ℝ, (3482219657/6450375 : ℝ) ≤ x ∧ x ≤ (3482219657/6450375 : ℝ) → |x-(2948/5 : ℝ)| ≤ (2 : ℝ)*(69/10 : ℝ)+(1/20 : ℝ) → False

private theorem check34 : claim34 := by
  unfold claim34
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim35 : Prop :=
  ∀ t z : ℝ, (2319 : ℝ) ≤ t → t ≤ (2327 : ℝ) → |z| ≤ (0 : ℝ) → |(3482219657/6450375 : ℝ)+(0 : ℝ)*t+z-(2948/5 : ℝ)| ≤ (2 : ℝ)*(69/10 : ℝ)+(1/20 : ℝ) → False

private theorem check35 : claim35 := by
  unfold claim35
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim36 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (11653/20 : ℝ) ≤ d → d ≤ (11853/20 : ℝ) → (11241/20 : ℝ) ≤ x+d ∧ x+d ≤ (12239/20 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (11653/20 : ℝ) ≤ (11853/20 : ℝ)) (by norm_num)

def claim37 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (11653/20 : ℝ) ≤ d → d ≤ (11853/20 : ℝ) → (2315/4 : ℝ) ≤ x+d ∧ x+d ≤ (11901/20 : ℝ)

private theorem check37 : claim37 := by
  unfold claim37
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (11653/20 : ℝ) ≤ (11853/20 : ℝ)) (by norm_num)

def claim38 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (11653/20 : ℝ) ≤ d → d ≤ (11853/20 : ℝ) → (11503/20 : ℝ) ≤ x+d ∧ x+d ≤ (11853/20 : ℝ)

private theorem check38 : claim38 := by
  unfold claim38
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (11653/20 : ℝ) ≤ (11853/20 : ℝ)) (by norm_num)

def claim39 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x ∧ x ≤ (0 : ℝ) → ∀ d : ℝ, (11653/20 : ℝ) ≤ d → d ≤ (11853/20 : ℝ) → (11653/20 : ℝ) ≤ x+d ∧ x+d ≤ (11931/20 : ℝ)

private theorem check39 : claim39 := by
  unfold claim39
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (11653/20 : ℝ) ≤ (11853/20 : ℝ)) (by norm_num)

def claim40 : Prop :=
  0 ≤ (7971290047/1000000000 : ℝ) ∧ (996/125 : ℝ)^2+(229/1000 : ℝ)^2 ≤ (7971290047/1000000000 : ℝ)^2

private theorem check40 : claim40 := by
  unfold claim40
  norm_num

def claim41 : Prop :=
  (977928044192321627610331983820511/54166762039541760000000000000000 : ℝ)*(15 : ℝ)+(1/2 : ℝ) = (3038070560429559899610331983820511/3611117469302784000000000000000 : ℝ)-(570 : ℝ)

private theorem check41 : claim41 := by
  unfold claim41
  norm_num

def claim42 : Prop :=
  ∀ x : ℝ, (3038070560429559899610331983820511/3611117469302784000000000000000 : ℝ) ≤ x ∧ x ≤ (3078920770562319566182345363507489/3611117469302784000000000000000 : ℝ) → |x-(570 : ℝ)| ≤ (2 : ℝ)*(15 : ℝ)+(1/2 : ℝ) → False

private theorem check42 : claim42 := by
  unfold claim42
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim43 : Prop :=
  ∀ t z : ℝ, (2519 : ℝ) ≤ t → t ≤ (2641 : ℝ) → |z| ≤ (7971290047/1000000000 : ℝ) → |(270783/500 : ℝ)+(2373/20000 : ℝ)*t+z-(570 : ℝ)| ≤ (2 : ℝ)*(15 : ℝ)+(1/2 : ℝ) → False

private theorem check43 : claim43 := by
  unfold claim43
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim44 : Prop :=
  (134218858423511166556235005991/21952349850009600000000000000 : ℝ)*(249/10 : ℝ)+(1/20 : ℝ) = (651774158802954366556235005991/881620475904000000000000000 : ℝ)-(587 : ℝ)

private theorem check44 : claim44 := by
  unfold claim44
  norm_num

def claim45 : Prop :=
  ∀ x : ℝ, (651774158802954366556235005991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (651799353058985412653865730009/881620475904000000000000000 : ℝ) → |x-(587 : ℝ)| ≤ (2 : ℝ)*(249/10 : ℝ)+(1/20 : ℝ) → False

private theorem check45 : claim45 := by
  unfold claim45
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim46 : Prop :=
  ∀ t z : ℝ, (1659 : ℝ) ≤ t → t ≤ (1661 : ℝ) → |z| ≤ (7971290047/1000000000 : ℝ) → |(270783/500 : ℝ)+(2373/20000 : ℝ)*t+z-(587 : ℝ)| ≤ (2 : ℝ)*(249/10 : ℝ)+(1/20 : ℝ) → False

private theorem check46 : claim46 := by
  unfold claim46
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim47 : Prop :=
  (41424365708625925097057036842751/1828128218834534400000000000000 : ℝ)*(81/10 : ℝ)+(1/20 : ℝ) = (173895953121580241897057036842751/225694841831424000000000000000 : ℝ)-(5869/10 : ℝ)

private theorem check47 : claim47 := by
  unfold claim47
  norm_num

def claim48 : Prop :=
  ∀ x : ℝ, (173895953121580241897057036842751/225694841831424000000000000000 : ℝ) ≤ x ∧ x ≤ (175017938064495755179379512789249/225694841831424000000000000000 : ℝ) → |x-(5869/10 : ℝ)| ≤ (2 : ℝ)*(81/10 : ℝ)+(1/20 : ℝ) → False

private theorem check48 : claim48 := by
  unfold claim48
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim49 : Prop :=
  ∀ t z : ℝ, (1967 : ℝ) ≤ t → t ≤ (1986 : ℝ) → |z| ≤ (7971290047/1000000000 : ℝ) → |(270783/500 : ℝ)+(2373/20000 : ℝ)*t+z-(5869/10 : ℝ)| ≤ (2 : ℝ)*(81/10 : ℝ)+(1/20 : ℝ) → False

private theorem check49 : claim49 := by
  unfold claim49
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim50 : Prop :=
  (72466219597128262871260954637/2908955739160576000000000000 : ℝ)*(87/10 : ℝ)+(1/20 : ℝ) = (803152004957873876613782863911/1003088185917440000000000000 : ℝ)-(5839/10 : ℝ)

private theorem check50 : claim50 := by
  unfold claim50
  norm_num

def claim51 : Prop :=
  ∀ x : ℝ, (803152004957873876613782863911/1003088185917440000000000000 : ℝ) ≤ x ∧ x ≤ (805545848466169530666656432089/1003088185917440000000000000 : ℝ) → |x-(5839/10 : ℝ)| ≤ (2 : ℝ)*(87/10 : ℝ)+(1/20 : ℝ) → False

private theorem check51 : claim51 := by
  unfold claim51
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim52 : Prop :=
  ∀ t z : ℝ, (2179 : ℝ) ≤ t → t ≤ (2194 : ℝ) → |z| ≤ (7971290047/1000000000 : ℝ) → |(270783/500 : ℝ)+(2373/20000 : ℝ)*t+z-(5839/10 : ℝ)| ≤ (2 : ℝ)*(87/10 : ℝ)+(1/20 : ℝ) → False

private theorem check52 : claim52 := by
  unfold claim52
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim53 : Prop :=
  (199211636304566483705128189991/6083181283737600000000000000 : ℝ)*(69/10 : ℝ)+(1/20 : ℝ) = (719059149921360083705128189991/881620475904000000000000000 : ℝ)-(2948/5 : ℝ)

private theorem check53 : claim53 := by
  unfold claim53
  norm_num

def claim54 : Prop :=
  ∀ x : ℝ, (719059149921360083705128189991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (720462846310004034977872642009/881620475904000000000000000 : ℝ) → |x-(2948/5 : ℝ)| ≤ (2 : ℝ)*(69/10 : ℝ)+(1/20 : ℝ) → False

private theorem check54 : claim54 := by
  unfold claim54
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim55 : Prop :=
  ∀ t z : ℝ, (2319 : ℝ) ≤ t → t ≤ (2327 : ℝ) → |z| ≤ (7971290047/1000000000 : ℝ) → |(270783/500 : ℝ)+(2373/20000 : ℝ)*t+z-(2948/5 : ℝ)| ≤ (2 : ℝ)*(69/10 : ℝ)+(1/20 : ℝ) → False

private theorem check55 : claim55 := by
  unfold claim55
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim56 : Prop :=
  ∀ x y d : ℝ, x ≤ (651799353058985412653865730009/881620475904000000000000000 : ℝ) → (719059149921360083705128189991/881620475904000000000000000 : ℝ) ≤ y → (10743/20 : ℝ) ≤ x+d → y+d ≤ (12069/20 : ℝ) → False

private theorem check56 : claim56 := by
  unfold claim56
  intro x y d a b c e
  exact HoldoutLaw.noShift a b c e (by norm_num)

def claim57 : Prop :=
  (515486830064935519494871810009/881620475904000000000000000 : ℝ) ≤ (591509585903953770197343567911/1003088185917440000000000000 : ℝ)

private theorem check57 : claim57 := by
  unfold claim57
  norm_num

def claim58 : Prop :=
  ∀ x : ℝ, (595985781118293927355645991/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (780002146818285282745090009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (515486830064935519494871810009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (591509585903953770197343567911/1003088185917440000000000000 : ℝ) → (11241/20 : ℝ) ≤ x+d ∧ x+d ≤ (12239/20 : ℝ)

private theorem check58 : claim58 := by
  unfold claim58
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (515486830064935519494871810009/881620475904000000000000000 : ℝ) ≤ (591509585903953770197343567911/1003088185917440000000000000 : ℝ)) (by norm_num)

def claim59 : Prop :=
  ∀ x : ℝ, (-1006388687844794186142963157249/225694841831424000000000000000 : ℝ) ≤ x ∧ x ≤ (-393198911611951598220487210751/225694841831424000000000000000 : ℝ) → ∀ d : ℝ, (515486830064935519494871810009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (591509585903953770197343567911/1003088185917440000000000000 : ℝ) → (2315/4 : ℝ) ≤ x+d ∧ x+d ≤ (11901/20 : ℝ)

private theorem check59 : claim59 := by
  unfold claim59
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (515486830064935519494871810009/881620475904000000000000000 : ℝ) ≤ (591509585903953770197343567911/1003088185917440000000000000 : ℝ)) (by norm_num)

def claim60 : Prop :=
  ∀ x : ℝ, (-1208462227165172090217136089/1003088185917440000000000000 : ℝ) ≤ x ∧ x ≤ (2970627480017045802656432089/1003088185917440000000000000 : ℝ) → ∀ d : ℝ, (515486830064935519494871810009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (591509585903953770197343567911/1003088185917440000000000000 : ℝ) → (11503/20 : ℝ) ≤ x+d ∧ x+d ≤ (11853/20 : ℝ)

private theorem check60 : claim60 := by
  unfold claim60
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (515486830064935519494871810009/881620475904000000000000000 : ℝ) ≤ (591509585903953770197343567911/1003088185917440000000000000 : ℝ)) (by norm_num)

def claim61 : Prop :=
  ∀ x : ℝ, (-1810659779469919494871810009/881620475904000000000000000 : ℝ) ≤ x ∧ x ≤ (429870764902108577872642009/881620475904000000000000000 : ℝ) → ∀ d : ℝ, (515486830064935519494871810009/881620475904000000000000000 : ℝ) ≤ d → d ≤ (591509585903953770197343567911/1003088185917440000000000000 : ℝ) → (11653/20 : ℝ) ≤ x+d ∧ x+d ≤ (11931/20 : ℝ)

private theorem check61 : claim61 := by
  unfold claim61
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (515486830064935519494871810009/881620475904000000000000000 : ℝ) ≤ (591509585903953770197343567911/1003088185917440000000000000 : ℝ)) (by norm_num)

def claim62 : Prop :=
  (268132631858251/500000000000 : ℝ) ≤ (1177817150201743/2000000000000 : ℝ) ∧ (1177817150201743/2000000000000 : ℝ) ≤ (2485054639369/3906250000 : ℝ)

private theorem check62 : claim62 := by
  unfold claim62
  norm_num

def claim63 : Prop :=
  (572392171406393/1000000000000 : ℝ) ≤ (1177817150201743/2000000000000 : ℝ) ∧ (1177817150201743/2000000000000 : ℝ) ≤ (607609067346339/1000000000000 : ℝ)

private theorem check63 : claim63 := by
  unfold claim63
  norm_num

def claim64 : Prop :=
  (563488518649271/1000000000000 : ℝ) ≤ (1177817150201743/2000000000000 : ℝ) ∧ (1177817150201743/2000000000000 : ℝ) ≤ (301277370618977/500000000000 : ℝ)

private theorem check64 : claim64 := by
  unfold claim64
  norm_num

def claim65 : Prop :=
  (575262408963789/1000000000000 : ℝ) ≤ (1177817150201743/2000000000000 : ℝ) ∧ (1177817150201743/2000000000000 : ℝ) ≤ (151375946348357/250000000000 : ℝ)

private theorem check65 : claim65 := by
  unfold claim65
  norm_num

def claim66 : Prop :=
  0 ≤ (2026388413/250000000 : ℝ) ∧ (81/10 : ℝ)^2+(3/10 : ℝ)^2 ≤ (2026388413/250000000 : ℝ)^2

private theorem check66 : claim66 := by
  unfold claim66
  norm_num

def claim67 : Prop :=
  (32310860402495420532916364821062607321/1799461273600000000000000000000000000 : ℝ)*(15 : ℝ)+(1/2 : ℝ) = (302251112525246261598749094463187821963/359892254720000000000000000000000000 : ℝ)-(570 : ℝ)

private theorem check67 : claim67 := by
  unfold claim67
  norm_num

def claim68 : Prop :=
  ∀ x : ℝ, (302251112525246261598749094463187821963/359892254720000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (311194320242439956699414105536812178037/359892254720000000000000000000000000 : ℝ) → |x-(570 : ℝ)| ≤ (2 : ℝ)*(15 : ℝ)+(1/2 : ℝ) → False

private theorem check68 : claim68 := by
  unfold claim68
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim69 : Prop :=
  ∀ t z : ℝ, (2519 : ℝ) ≤ t → t ≤ (2641 : ℝ) → |z| ≤ (2026388413/250000000 : ℝ) → |(5417/10 : ℝ)+(3/25 : ℝ)*t+z-(570 : ℝ)| ≤ (2 : ℝ)*(15 : ℝ)+(1/2 : ℝ) → False

private theorem check69 : claim69 := by
  unfold claim69
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim70 : Prop :=
  (13119109001468314336090721435954803/2187821568000000000000000000000000 : ℝ)*(249/10 : ℝ)+(1/20 : ℝ) = (64699858057468314336090721435954803/87864320000000000000000000000000 : ℝ)-(587 : ℝ)

private theorem check70 : claim70 := by
  unfold claim70
  norm_num

def claim71 : Prop :=
  ∀ x : ℝ, (64699858057468314336090721435954803/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (64779914849554255755429278564045197/87864320000000000000000000000000 : ℝ) → |x-(587 : ℝ)| ≤ (2 : ℝ)*(249/10 : ℝ)+(1/20 : ℝ) → False

private theorem check71 : claim71 := by
  unfold claim71
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim72 : Prop :=
  ∀ t z : ℝ, (1659 : ℝ) ≤ t → t ≤ (1661 : ℝ) → |z| ≤ (2026388413/250000000 : ℝ) → |(5417/10 : ℝ)+(3/25 : ℝ)*t+z-(587 : ℝ)| ≤ (2 : ℝ)*(249/10 : ℝ)+(1/20 : ℝ) → False

private theorem check72 : claim72 := by
  unfold claim72
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim73 : Prop :=
  (1481936386815337048265636812793227961/60731817984000000000000000000000000 : ℝ)*(81/10 : ℝ)+(1/20 : ℝ) = (17648231592190011144796910438379683883/22493265920000000000000000000000000 : ℝ)-(5869/10 : ℝ)

private theorem check73 : claim73 := by
  unfold claim73
  norm_num

def claim74 : Prop :=
  ∀ x : ℝ, (17648231592190011144796910438379683883/22493265920000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (17681674310027771019396369561620316117/22493265920000000000000000000000000 : ℝ) → |x-(5869/10 : ℝ)| ≤ (2 : ℝ)*(81/10 : ℝ)+(1/20 : ℝ) → False

private theorem check74 : claim74 := by
  unfold claim74
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim75 : Prop :=
  ∀ t z : ℝ, (1967 : ℝ) ≤ t → t ≤ (1986 : ℝ) → |z| ≤ (2026388413/250000000 : ℝ) → |(5417/10 : ℝ)+(3/25 : ℝ)*t+z-(5869/10 : ℝ)| ≤ (2 : ℝ)*(81/10 : ℝ)+(1/20 : ℝ) → False

private theorem check75 : claim75 := by
  unfold claim75
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim76 : Prop :=
  (192179232407187209045142892923593227/7827656540160000000000000000000000 : ℝ)*(87/10 : ℝ)+(1/20 : ℝ) = (717576937766547209045142892923593227/899730636800000000000000000000000 : ℝ)-(5839/10 : ℝ)

private theorem check76 : claim76 := by
  unfold claim76
  norm_num

def claim77 : Prop :=
  ∀ x : ℝ, (717576937766547209045142892923593227/899730636800000000000000000000000 : ℝ) ≤ x ∧ x ≤ (723907883920366569693647507076406773/899730636800000000000000000000000 : ℝ) → |x-(5839/10 : ℝ)| ≤ (2 : ℝ)*(87/10 : ℝ)+(1/20 : ℝ) → False

private theorem check77 : claim77 := by
  unfold claim77
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim78 : Prop :=
  ∀ t z : ℝ, (2179 : ℝ) ≤ t → t ≤ (2194 : ℝ) → |z| ≤ (2026388413/250000000 : ℝ) → |(5417/10 : ℝ)+(3/25 : ℝ)*t+z-(5839/10 : ℝ)| ≤ (2 : ℝ)*(87/10 : ℝ)+(1/20 : ℝ) → False

private theorem check78 : claim78 := by
  unfold claim78
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim79 : Prop :=
  (6667479718401275347230240478651601/202087936000000000000000000000000 : ℝ)*(69/10 : ℝ)+(1/20 : ℝ) = (71811635443203826041690721435954803/87864320000000000000000000000000 : ℝ)-(2948/5 : ℝ)

private theorem check79 : claim79 := by
  unfold claim79
  norm_num

def claim80 : Prop :=
  ∀ x : ℝ, (71811635443203826041690721435954803/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (72164735402730949791909278564045197/87864320000000000000000000000000 : ℝ) → |x-(2948/5 : ℝ)| ≤ (2 : ℝ)*(69/10 : ℝ)+(1/20 : ℝ) → False

private theorem check80 : claim80 := by
  unfold claim80
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim81 : Prop :=
  ∀ t z : ℝ, (2319 : ℝ) ≤ t → t ≤ (2327 : ℝ) → |z| ≤ (2026388413/250000000 : ℝ) → |(5417/10 : ℝ)+(3/25 : ℝ)*t+z-(2948/5 : ℝ)| ≤ (2 : ℝ)*(69/10 : ℝ)+(1/20 : ℝ) → False

private theorem check81 : claim81 := by
  unfold claim81
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim82 : Prop :=
  ∀ x y d : ℝ, x ≤ (64779914849554255755429278564045197/87864320000000000000000000000000 : ℝ) → (71811635443203826041690721435954803/87864320000000000000000000000000 : ℝ) ≤ y → (10743/20 : ℝ) ≤ x+d → y+d ≤ (12069/20 : ℝ) → False

private theorem check82 : claim82 := by
  unfold claim82
  intro x y d a b c e
  exact HoldoutLaw.noShift a b c e (by norm_num)

def claim83 : Prop :=
  (51429495718396173958309278564045197/87864320000000000000000000000000 : ℝ) ≤ (13202613726084726874307310438379683883/22493265920000000000000000000000000 : ℝ)

private theorem check83 : claim83 := by
  unfold claim83
  norm_num

def claim84 : Prop :=
  ∀ x : ℝ, (-388272912131685663909278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-329303556845744244570721435954803/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (51429495718396173958309278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (13202613726084726874307310438379683883/22493265920000000000000000000000000 : ℝ) → (11241/20 : ℝ) ≤ x+d ∧ x+d ≤ (12239/20 : ℝ)

private theorem check84 : claim84 := by
  unfold claim84
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (51429495718396173958309278564045197/87864320000000000000000000000000 : ℝ) ≤ (13202613726084726874307310438379683883/22493265920000000000000000000000000 : ℝ)) (by norm_num)

def claim85 : Prop :=
  ∀ x : ℝ, (103034309271611144796910438379683883/22493265920000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (182004159611273125692689561620316117/22493265920000000000000000000000000 : ℝ) → ∀ d : ℝ, (51429495718396173958309278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (13202613726084726874307310438379683883/22493265920000000000000000000000000 : ℝ) → (2315/4 : ℝ) ≤ x+d ∧ x+d ≤ (11901/20 : ℝ)

private theorem check85 : claim85 := by
  unfold claim85
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (51429495718396173958309278564045197/87864320000000000000000000000000 : ℝ) ≤ (13202613726084726874307310438379683883/22493265920000000000000000000000000 : ℝ)) (by norm_num)

def claim86 : Prop :=
  ∀ x : ℝ, (-5068715098476790954857107076406773/899730636800000000000000000000000 : ℝ) ≤ x ∧ x ≤ (-357284090897430306352492923593227/899730636800000000000000000000000 : ℝ) → ∀ d : ℝ, (51429495718396173958309278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (13202613726084726874307310438379683883/22493265920000000000000000000000000 : ℝ) → (11503/20 : ℝ) ≤ x+d ∧ x+d ≤ (11853/20 : ℝ)

private theorem check86 : claim86 := by
  unfold claim86
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (51429495718396173958309278564045197/87864320000000000000000000000000 : ℝ) ≤ (13202613726084726874307310438379683883/22493265920000000000000000000000000 : ℝ)) (by norm_num)

def claim87 : Prop :=
  ∀ x : ℝ, (-235349670396173958309278564045197/87864320000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (33400541930949791909278564045197/87864320000000000000000000000000 : ℝ) → ∀ d : ℝ, (51429495718396173958309278564045197/87864320000000000000000000000000 : ℝ) ≤ d → d ≤ (13202613726084726874307310438379683883/22493265920000000000000000000000000 : ℝ) → (11653/20 : ℝ) ≤ x+d ∧ x+d ≤ (11931/20 : ℝ)

private theorem check87 : claim87 := by
  unfold claim87
  intro x hx
  exact HoldoutLaw.inside hx (by norm_num : (51429495718396173958309278564045197/87864320000000000000000000000000 : ℝ) ≤ (13202613726084726874307310438379683883/22493265920000000000000000000000000 : ℝ)) (by norm_num)

def claim88 : Prop :=
  (270448932487357/500000000000 : ℝ) ≤ (1173939188455027/2000000000000 : ℝ) ∧ (1173939188455027/2000000000000 : ℝ) ≤ (25650760196413/40000000000 : ℝ)

private theorem check88 : claim88 := by
  unfold claim88
  norm_num

def claim89 : Prop :=
  (281279252662809/500000000000 : ℝ) ≤ (1173939188455027/2000000000000 : ℝ) ∧ (1173939188455027/2000000000000 : ℝ) ≤ (598569325595127/1000000000000 : ℝ)

private theorem check89 : claim89 := by
  unfold claim89
  norm_num

def claim90 : Prop :=
  (56684710167963/100000000000 : ℝ) ≤ (1173939188455027/2000000000000 : ℝ) ∧ (1173939188455027/2000000000000 : ℝ) ≤ (37936474453087/62500000000 : ℝ)

private theorem check90 : claim90 := by
  unfold claim90
  norm_num

def claim91 : Prop :=
  (5753698628599/10000000000 : ℝ) ≤ (1173939188455027/2000000000000 : ℝ) ∧ (1173939188455027/2000000000000 : ℝ) ≤ (121225711469199/200000000000 : ℝ)

private theorem check91 : claim91 := by
  unfold claim91
  norm_num

theorem constraints : ((((((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) ∧ ((claim5 ∧ (claim6 ∧ claim7)) ∧ (claim8 ∧ (claim9 ∧ claim10)))) ∧ (((claim11 ∧ (claim12 ∧ claim13)) ∧ (claim14 ∧ (claim15 ∧ claim16))) ∧ ((claim17 ∧ (claim18 ∧ claim19)) ∧ (claim20 ∧ (claim21 ∧ claim22))))) ∧ ((((claim23 ∧ claim24) ∧ (claim25 ∧ (claim26 ∧ claim27))) ∧ ((claim28 ∧ (claim29 ∧ claim30)) ∧ (claim31 ∧ (claim32 ∧ claim33)))) ∧ (((claim34 ∧ (claim35 ∧ claim36)) ∧ (claim37 ∧ (claim38 ∧ claim39))) ∧ ((claim40 ∧ (claim41 ∧ claim42)) ∧ (claim43 ∧ (claim44 ∧ claim45)))))) ∧ (((((claim46 ∧ claim47) ∧ (claim48 ∧ (claim49 ∧ claim50))) ∧ ((claim51 ∧ (claim52 ∧ claim53)) ∧ (claim54 ∧ (claim55 ∧ claim56)))) ∧ (((claim57 ∧ (claim58 ∧ claim59)) ∧ (claim60 ∧ (claim61 ∧ claim62))) ∧ ((claim63 ∧ (claim64 ∧ claim65)) ∧ (claim66 ∧ (claim67 ∧ claim68))))) ∧ ((((claim69 ∧ claim70) ∧ (claim71 ∧ (claim72 ∧ claim73))) ∧ ((claim74 ∧ (claim75 ∧ claim76)) ∧ (claim77 ∧ (claim78 ∧ claim79)))) ∧ (((claim80 ∧ (claim81 ∧ claim82)) ∧ (claim83 ∧ (claim84 ∧ claim85))) ∧ ((claim86 ∧ (claim87 ∧ claim88)) ∧ (claim89 ∧ (claim90 ∧ claim91))))))) :=
  ⟨⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩, ⟨⟨check5, ⟨check6, check7⟩⟩, ⟨check8, ⟨check9, check10⟩⟩⟩⟩, ⟨⟨⟨check11, ⟨check12, check13⟩⟩, ⟨check14, ⟨check15, check16⟩⟩⟩, ⟨⟨check17, ⟨check18, check19⟩⟩, ⟨check20, ⟨check21, check22⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check23, check24⟩, ⟨check25, ⟨check26, check27⟩⟩⟩, ⟨⟨check28, ⟨check29, check30⟩⟩, ⟨check31, ⟨check32, check33⟩⟩⟩⟩, ⟨⟨⟨check34, ⟨check35, check36⟩⟩, ⟨check37, ⟨check38, check39⟩⟩⟩, ⟨⟨check40, ⟨check41, check42⟩⟩, ⟨check43, ⟨check44, check45⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check46, check47⟩, ⟨check48, ⟨check49, check50⟩⟩⟩, ⟨⟨check51, ⟨check52, check53⟩⟩, ⟨check54, ⟨check55, check56⟩⟩⟩⟩, ⟨⟨⟨check57, ⟨check58, check59⟩⟩, ⟨check60, ⟨check61, check62⟩⟩⟩, ⟨⟨check63, ⟨check64, check65⟩⟩, ⟨check66, ⟨check67, check68⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check69, check70⟩, ⟨check71, ⟨check72, check73⟩⟩⟩, ⟨⟨check74, ⟨check75, check76⟩⟩, ⟨check77, ⟨check78, check79⟩⟩⟩⟩, ⟨⟨⟨check80, ⟨check81, check82⟩⟩, ⟨check83, ⟨check84, check85⟩⟩⟩, ⟨⟨check86, ⟨check87, check88⟩⟩, ⟨check89, ⟨check90, check91⟩⟩⟩⟩⟩⟩⟩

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
