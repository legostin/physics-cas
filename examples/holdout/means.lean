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
  (1601166410187/90509926000 : ℝ)*(13/2 : ℝ)+(1/20 : ℝ) = (9790922252787/13924604000 : ℝ)-(5881/10 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  ∀ x : ℝ, (9790922252787/13924604000 : ℝ) ≤ x ∧ x ≤ (10697882086523/13924604000 : ℝ) → |x-(5881/10 : ℝ)| ≤ (2 : ℝ)*(13/2 : ℝ)+(1/20 : ℝ) → False

private theorem check5 : claim5 := by
  unfold claim5
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim6 : Prop :=
  ∀ t z : ℝ, (1659 : ℝ) ≤ t → t ≤ (2327 : ℝ) → |z| ≤ (0 : ℝ) → |(7538457635769/13924604000 : ℝ)+(612139/6278000 : ℝ)*t+z-(5881/10 : ℝ)| ≤ (2 : ℝ)*(13/2 : ℝ)+(1/20 : ℝ) → False

private theorem check6 : claim6 := by
  unfold claim6
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim7 : Prop :=
  (382537811/193511250 : ℝ)*(15 : ℝ)+(1/2 : ℝ) = (570 : ℝ)-(3482219657/6450375 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (1243693447/167709750 : ℝ)*(13/2 : ℝ)+(1/20 : ℝ) = (5881/10 : ℝ)-(3482219657/6450375 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  ∀ x : ℝ, (3482219657/6450375 : ℝ) ≤ x ∧ x ≤ (3482219657/6450375 : ℝ) → |x-(5881/10 : ℝ)| ≤ (2 : ℝ)*(13/2 : ℝ)+(1/20 : ℝ) → False

private theorem check9 : claim9 := by
  unfold claim9
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim10 : Prop :=
  ∀ t z : ℝ, (1659 : ℝ) ≤ t → t ≤ (2327 : ℝ) → |z| ≤ (0 : ℝ) → |(3482219657/6450375 : ℝ)+(0 : ℝ)*t+z-(5881/10 : ℝ)| ≤ (2 : ℝ)*(13/2 : ℝ)+(1/20 : ℝ) → False

private theorem check10 : claim10 := by
  unfold claim10
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim11 : Prop :=
  0 ≤ (7971290047/1000000000 : ℝ) ∧ (996/125 : ℝ)^2+(229/1000 : ℝ)^2 ≤ (7971290047/1000000000 : ℝ)^2

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  (977928044192321627610331983820511/54166762039541760000000000000000 : ℝ)*(15 : ℝ)+(1/2 : ℝ) = (3038070560429559899610331983820511/3611117469302784000000000000000 : ℝ)-(570 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  ∀ x : ℝ, (3038070560429559899610331983820511/3611117469302784000000000000000 : ℝ) ≤ x ∧ x ≤ (3078920770562319566182345363507489/3611117469302784000000000000000 : ℝ) → |x-(570 : ℝ)| ≤ (2 : ℝ)*(15 : ℝ)+(1/2 : ℝ) → False

private theorem check13 : claim13 := by
  unfold claim13
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim14 : Prop :=
  ∀ t z : ℝ, (2519 : ℝ) ≤ t → t ≤ (2641 : ℝ) → |z| ≤ (7971290047/1000000000 : ℝ) → |(270783/500 : ℝ)+(2373/20000 : ℝ)*t+z-(570 : ℝ)| ≤ (2 : ℝ)*(15 : ℝ)+(1/2 : ℝ) → False

private theorem check14 : claim14 := by
  unfold claim14
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim15 : Prop :=
  (671739342898495261209119585715923/28888939754422272000000000000000 : ℝ)*(13/2 : ℝ)+(1/20 : ℝ) = (42714671290807356949318554614306999/57777879508844544000000000000000 : ℝ)-(5881/10 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  ∀ x : ℝ, (42714671290807356949318554614306999/57777879508844544000000000000000 : ℝ) ≤ x ∧ x ≤ (47380701114780201268497052861917001/57777879508844544000000000000000 : ℝ) → |x-(5881/10 : ℝ)| ≤ (2 : ℝ)*(13/2 : ℝ)+(1/20 : ℝ) → False

private theorem check16 : claim16 := by
  unfold claim16
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim17 : Prop :=
  ∀ t z : ℝ, (1659 : ℝ) ≤ t → t ≤ (2327 : ℝ) → |z| ≤ (7971290047/1000000000 : ℝ) → |(270783/500 : ℝ)+(2373/20000 : ℝ)*t+z-(5881/10 : ℝ)| ≤ (2 : ℝ)*(13/2 : ℝ)+(1/20 : ℝ) → False

private theorem check17 : claim17 := by
  unfold claim17
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim18 : Prop :=
  0 ≤ (2026388413/250000000 : ℝ) ∧ (81/10 : ℝ)^2+(3/10 : ℝ)^2 ≤ (2026388413/250000000 : ℝ)^2

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  (32310860402495420532916364821062607321/1799461273600000000000000000000000000 : ℝ)*(15 : ℝ)+(1/2 : ℝ) = (302251112525246261598749094463187821963/359892254720000000000000000000000000 : ℝ)-(570 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  ∀ x : ℝ, (302251112525246261598749094463187821963/359892254720000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (311194320242439956699414105536812178037/359892254720000000000000000000000000 : ℝ) → |x-(570 : ℝ)| ≤ (2 : ℝ)*(15 : ℝ)+(1/2 : ℝ) → False

private theorem check20 : claim20 := by
  unfold claim20
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim21 : Prop :=
  ∀ t z : ℝ, (2519 : ℝ) ≤ t → t ≤ (2641 : ℝ) → |z| ≤ (2026388413/250000000 : ℝ) → |(5417/10 : ℝ)+(3/25 : ℝ)*t+z-(570 : ℝ)| ≤ (2 : ℝ)*(15 : ℝ)+(1/2 : ℝ) → False

private theorem check21 : claim21 := by
  unfold claim21
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim22 : Prop :=
  (213359955383584202376130130127343500867/9357198622720000000000000000000000000 : ℝ)*(13/2 : ℝ)+(1/20 : ℝ) = (1060042473837856202376130130127343500867/1439569018880000000000000000000000000 : ℝ)-(5881/10 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  ∀ x : ℝ, (1060042473837856202376130130127343500867/1439569018880000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (1182347025414048541097021869872656499133/1439569018880000000000000000000000000 : ℝ) → |x-(5881/10 : ℝ)| ≤ (2 : ℝ)*(13/2 : ℝ)+(1/20 : ℝ) → False

private theorem check23 : claim23 := by
  unfold claim23
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim24 : Prop :=
  ∀ t z : ℝ, (1659 : ℝ) ≤ t → t ≤ (2327 : ℝ) → |z| ≤ (2026388413/250000000 : ℝ) → |(5417/10 : ℝ)+(3/25 : ℝ)*t+z-(5881/10 : ℝ)| ≤ (2 : ℝ)*(13/2 : ℝ)+(1/20 : ℝ) → False

private theorem check24 : claim24 := by
  unfold claim24
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

theorem constraints : ((((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ (claim9 ∧ (claim10 ∧ claim11)))) ∧ (((claim12 ∧ (claim13 ∧ claim14)) ∧ (claim15 ∧ (claim16 ∧ claim17))) ∧ ((claim18 ∧ (claim19 ∧ claim20)) ∧ ((claim21 ∧ claim22) ∧ (claim23 ∧ claim24))))) :=
  ⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨check9, ⟨check10, check11⟩⟩⟩⟩, ⟨⟨⟨check12, ⟨check13, check14⟩⟩, ⟨check15, ⟨check16, check17⟩⟩⟩, ⟨⟨check18, ⟨check19, check20⟩⟩, ⟨⟨check21, check22⟩, ⟨check23, check24⟩⟩⟩⟩⟩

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
