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
  (1886025753801/320265892000 : ℝ)*(23 : ℝ)+(1/2 : ℝ) = (9732540107801/13924604000 : ℝ)-(563 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  ∀ x : ℝ, (9732540107801/13924604000 : ℝ) ≤ x ∧ x ≤ (9758336869539/13924604000 : ℝ) → |x-(563 : ℝ)| ≤ (2 : ℝ)*(23 : ℝ)+(1/2 : ℝ) → False

private theorem check2 : claim2 := by
  unfold claim2
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim3 : Prop :=
  ∀ t z : ℝ, (1616 : ℝ) ≤ t → t ≤ (1635 : ℝ) → |z| ≤ (0 : ℝ) → |(7538457635769/13924604000 : ℝ)+(612139/6278000 : ℝ)*t+z-(563 : ℝ)| ≤ (2 : ℝ)*(23 : ℝ)+(1/2 : ℝ) → False

private theorem check3 : claim3 := by
  unfold claim3
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim4 : Prop :=
  (1914160438363/501285744000 : ℝ)*(36 : ℝ)+(1/2 : ℝ) = (9231539840363/13924604000 : ℝ)-(525 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  ∀ x : ℝ, (9231539840363/13924604000 : ℝ) ≤ x ∧ x ≤ (9264125223611/13924604000 : ℝ) → |x-(525 : ℝ)| ≤ (2 : ℝ)*(36 : ℝ)+(1/2 : ℝ) → False

private theorem check5 : claim5 := by
  unfold claim5
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim6 : Prop :=
  ∀ t z : ℝ, (1247 : ℝ) ≤ t → t ≤ (1271 : ℝ) → |z| ≤ (0 : ℝ) → |(7538457635769/13924604000 : ℝ)+(612139/6278000 : ℝ)*t+z-(525 : ℝ)| ≤ (2 : ℝ)*(36 : ℝ)+(1/2 : ℝ) → False

private theorem check6 : claim6 := by
  unfold claim6
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim7 : Prop :=
  (386103002881/61268257600 : ℝ)*(22 : ℝ)+(1/2 : ℝ) = (1947051111281/2784920800 : ℝ)-(560 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  ∀ x : ℝ, (1947051111281/2784920800 : ℝ) ≤ x ∧ x ≤ (9797710874297/13924604000 : ℝ) → |x-(560 : ℝ)| ≤ (2 : ℝ)*(22 : ℝ)+(1/2 : ℝ) → False

private theorem check8 : claim8 := by
  unfold claim8
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim9 : Prop :=
  ∀ t z : ℝ, (1618 : ℝ) ≤ t → t ≤ (1664 : ℝ) → |z| ≤ (0 : ℝ) → |(7538457635769/13924604000 : ℝ)+(612139/6278000 : ℝ)*t+z-(560 : ℝ)| ≤ (2 : ℝ)*(22 : ℝ)+(1/2 : ℝ) → False

private theorem check9 : claim9 := by
  unfold claim9
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim10 : Prop :=
  (292232561/296717250 : ℝ)*(23 : ℝ)+(1/2 : ℝ) = (563 : ℝ)-(3482219657/6450375 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  (185095189/464427000 : ℝ)*(36 : ℝ)+(1/2 : ℝ) = (3482219657/6450375 : ℝ)-(525 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  (253530311/283816500 : ℝ)*(22 : ℝ)+(1/2 : ℝ) = (560 : ℝ)-(3482219657/6450375 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  0 ≤ (7971290047/1000000000 : ℝ) ∧ (996/125 : ℝ)^2+(229/1000 : ℝ)^2 ≤ (7971290047/1000000000 : ℝ)^2

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  (38611822671507005212130159146751/5190981362122752000000000000000 : ℝ)*(23 : ℝ)+(1/2 : ℝ) = (165790866043514429212130159146751/225694841831424000000000000000 : ℝ)-(563 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  ∀ x : ℝ, (165790866043514429212130159146751/225694841831424000000000000000 : ℝ) ≤ x ∧ x ≤ (166499012397803310763250144725249/225694841831424000000000000000 : ℝ) → |x-(563 : ℝ)| ≤ (2 : ℝ)*(23 : ℝ)+(1/2 : ℝ) → False

private theorem check15 : claim15 := by
  unfold claim15
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim16 : Prop :=
  ∀ t z : ℝ, (1616 : ℝ) ≤ t → t ≤ (1635 : ℝ) → |z| ≤ (7971290047/1000000000 : ℝ) → |(270783/500 : ℝ)+(2373/20000 : ℝ)*t+z-(563 : ℝ)| ≤ (2 : ℝ)*(23 : ℝ)+(1/2 : ℝ) → False

private theorem check16 : claim16 := by
  unfold claim16
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim17 : Prop :=
  (255475687056478638987420925991/56423710457856000000000000000 : ℝ)*(36 : ℝ)+(1/2 : ℝ) = (1079105127212126638987420925991/1567325290496000000000000000 : ℝ)-(525 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  ∀ x : ℝ, (1079105127212126638987420925991/1567325290496000000000000000 : ℝ) ≤ x ∧ x ≤ (1084919557922224292322335490009/1567325290496000000000000000 : ℝ) → |x-(525 : ℝ)| ≤ (2 : ℝ)*(36 : ℝ)+(1/2 : ℝ) → False

private theorem check18 : claim18 := by
  unfold claim18
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim19 : Prop :=
  ∀ t z : ℝ, (1247 : ℝ) ≤ t → t ≤ (1271 : ℝ) → |z| ≤ (7971290047/1000000000 : ℝ) → |(270783/500 : ℝ)+(2373/20000 : ℝ)*t+z-(525 : ℝ)| ≤ (2 : ℝ)*(36 : ℝ)+(1/2 : ℝ) → False

private theorem check19 : claim19 := by
  unfold claim19
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim20 : Prop :=
  (14319009833507713271776497683749/1805558734651392000000000000000 : ℝ)*(22 : ℝ)+(1/2 : ℝ) = (663516943554637453989541474521239/902779367325696000000000000000 : ℝ)-(560 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  ∀ x : ℝ, (663516943554637453989541474521239/902779367325696000000000000000 : ℝ) ≤ x ∧ x ≤ (667466239162046210423343124262761/902779367325696000000000000000 : ℝ) → |x-(560 : ℝ)| ≤ (2 : ℝ)*(22 : ℝ)+(1/2 : ℝ) → False

private theorem check21 : claim21 := by
  unfold claim21
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim22 : Prop :=
  ∀ t z : ℝ, (1618 : ℝ) ≤ t → t ≤ (1664 : ℝ) → |z| ≤ (7971290047/1000000000 : ℝ) → |(270783/500 : ℝ)+(2373/20000 : ℝ)*t+z-(560 : ℝ)| ≤ (2 : ℝ)*(22 : ℝ)+(1/2 : ℝ) → False

private theorem check22 : claim22 := by
  unfold claim22
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim23 : Prop :=
  0 ≤ (2026388413/250000000 : ℝ) ∧ (81/10 : ℝ)^2+(3/10 : ℝ)^2 ≤ (2026388413/250000000 : ℝ)^2

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  (162633921694082824695573497320855821/22493265920000000000000000000000000 : ℝ)*(23 : ℝ)+(1/2 : ℝ) = (16415535544883904967998190438379683883/22493265920000000000000000000000000 : ℝ)-(563 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  ∀ x : ℝ, (16415535544883904967998190438379683883/22493265920000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (16458676911193355031807249561620316117/22493265920000000000000000000000000 : ℝ) → |x-(563 : ℝ)| ≤ (2 : ℝ)*(23 : ℝ)+(1/2 : ℝ) → False

private theorem check25 : claim25 := by
  unfold claim25
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim26 : Prop :=
  ∀ t z : ℝ, (1616 : ℝ) ≤ t → t ≤ (1635 : ℝ) → |z| ≤ (2026388413/250000000 : ℝ) → |(5417/10 : ℝ)+(3/25 : ℝ)*t+z-(563 : ℝ)| ≤ (2 : ℝ)*(23 : ℝ)+(1/2 : ℝ) → False

private theorem check26 : claim26 := by
  unfold claim26
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim27 : Prop :=
  (24642977708867946627930721435954803/5623316480000000000000000000000000 : ℝ)*(36 : ℝ)+(1/2 : ℝ) = (960550001939811519651376492923593227/1405829120000000000000000000000000 : ℝ)-(525 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  norm_num

def claim28 : Prop :=
  ∀ x : ℝ, (960550001939811519651376492923593227/1405829120000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (972189098192301040640463507076406773/1405829120000000000000000000000000 : ℝ) → |x-(525 : ℝ)| ≤ (2 : ℝ)*(36 : ℝ)+(1/2 : ℝ) → False

private theorem check28 : claim28 := by
  unfold claim28
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim29 : Prop :=
  ∀ t z : ℝ, (1247 : ℝ) ≤ t → t ≤ (1271 : ℝ) → |z| ≤ (2026388413/250000000 : ℝ) → |(5417/10 : ℝ)+(3/25 : ℝ)*t+z-(525 : ℝ)| ≤ (2 : ℝ)*(36 : ℝ)+(1/2 : ℝ) → False

private theorem check29 : claim29 := by
  unfold claim29
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

def claim30 : Prop :=
  (15232240036660388124831351639620090787/1979407400960000000000000000000000000 : ℝ)*(22 : ℝ)+(1/2 : ℝ) = (65662142229300388124831351639620090787/89973063680000000000000000000000000 : ℝ)-(560 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  ∀ x : ℝ, (65662142229300388124831351639620090787/89973063680000000000000000000000000 : ℝ) ≤ x ∧ x ≤ (66463231965658533279420808360379909213/89973063680000000000000000000000000 : ℝ) → |x-(560 : ℝ)| ≤ (2 : ℝ)*(22 : ℝ)+(1/2 : ℝ) → False

private theorem check31 : claim31 := by
  unfold claim31
  intro x hx hy
  exact HoldoutLaw.miss hx hy (by norm_num)

def claim32 : Prop :=
  ∀ t z : ℝ, (1618 : ℝ) ≤ t → t ≤ (1664 : ℝ) → |z| ≤ (2026388413/250000000 : ℝ) → |(5417/10 : ℝ)+(3/25 : ℝ)*t+z-(560 : ℝ)| ≤ (2 : ℝ)*(22 : ℝ)+(1/2 : ℝ) → False

private theorem check32 : claim32 := by
  unfold claim32
  intro t z hl hh hz hy
  rcases abs_le.mp hy with ⟨q,r⟩
  rcases abs_le.mp hz with ⟨s,v⟩
  linarith

theorem constraints : (((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ claim7))) ∧ (((claim8 ∧ claim9) ∧ (claim10 ∧ claim11)) ∧ ((claim12 ∧ claim13) ∧ (claim14 ∧ claim15)))) ∧ ((((claim16 ∧ claim17) ∧ (claim18 ∧ claim19)) ∧ ((claim20 ∧ claim21) ∧ (claim22 ∧ claim23))) ∧ (((claim24 ∧ claim25) ∧ (claim26 ∧ claim27)) ∧ ((claim28 ∧ claim29) ∧ (claim30 ∧ (claim31 ∧ claim32)))))) :=
  ⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, check7⟩⟩⟩, ⟨⟨⟨check8, check9⟩, ⟨check10, check11⟩⟩, ⟨⟨check12, check13⟩, ⟨check14, check15⟩⟩⟩⟩, ⟨⟨⟨⟨check16, check17⟩, ⟨check18, check19⟩⟩, ⟨⟨check20, check21⟩, ⟨check22, check23⟩⟩⟩, ⟨⟨⟨check24, check25⟩, ⟨check26, check27⟩⟩, ⟨⟨check28, check29⟩, ⟨check30, ⟨check31, check32⟩⟩⟩⟩⟩⟩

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
