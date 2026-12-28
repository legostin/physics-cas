-- General transfer lemmas and representative scalar checks. The observations,
-- construction of the domain, full tree and matrix tests are external.
import PhysicsCAS.Predict

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  2*(10827829/1419000 : ℝ) = (923/20 : ℝ)*(124/5 : ℝ)*(10827829/812036940 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  ∀ s t : ℝ, 1/(9700 : ℝ) ≤ s → (74178624839926949506821128686935486064957580073036120482859269438400087130856943244369/2235027904746712221183946600834644665524210935738616556450929500000000000000000000000 : ℝ)*s ≤ t → s*t ≤ (4882020202239174984237817165350200663868283070061284548218750000000000000000000000000000000000000/1721651600741314021279784386081527517358889281390135652201556615660426719249594152268107557760584209989 : ℝ) → (1/9700 : ℝ) ≤ s ∧ s ≤ (3/9700 : ℝ) ∧ (33/9700 : ℝ) ≤ t ∧ t ≤ (267/9700 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro s t a b c
  have d := MixingLaw.box (T := (9700 : ℝ)) (by norm_num) a (by norm_num) b c
  have f : (74178624839926949506821128686935486064957580073036120482859269438400087130856943244369/2235027904746712221183946600834644665524210935738616556450929500000000000000000000000 : ℝ)*s^2 ≤ (74178624839926949506821128686935486064957580073036120482859269438400087130856943244369/2235027904746712221183946600834644665524210935738616556450929500000000000000000000000 : ℝ)*(3/9700 : ℝ)^2 := d.2.2.1.trans (by norm_num)
  exact ⟨le_trans (by norm_num) a, le_of_sq_le_sq (le_of_mul_le_mul_left f (by norm_num)) (by norm_num),
    le_trans (by norm_num) d.1, d.2.1.trans (by norm_num)⟩

def claim2 : Prop :=
  (-1 : ℝ)^2+(0 : ℝ)^2=1

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  (-1 : ℝ)*(-1 : ℝ)+(0 : ℝ)*(0 : ℝ)=1

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  (-1 : ℝ)*(-1 : ℝ)+(0 : ℝ)*(1/47 : ℝ)=1

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  (0 : ℝ)^2+(1 : ℝ)^2=1

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  (0 : ℝ)*(-1/24 : ℝ)+(1 : ℝ)*(1 : ℝ)=1

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (0 : ℝ)*(1/24 : ℝ)+(1 : ℝ)*(1 : ℝ)=1

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (1 : ℝ)^2+(0 : ℝ)^2=1

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  (1 : ℝ)*(1 : ℝ)+(0 : ℝ)*(1/47 : ℝ)=1

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (1 : ℝ)*(1 : ℝ)+(0 : ℝ)*(0 : ℝ)=1

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  (-165077666665 : ℝ) + (-877978708030 : ℝ) + (1596997138638 : ℝ) + (-1242585837569 : ℝ) + (496825770735 : ℝ) + (26984836368 : ℝ) + (289678640008 : ℝ) + (-124844173485 : ℝ) = 0

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  (-165077666665 : ℝ)*(2700 : ℝ) + (-877978708030 : ℝ)*(-903/20 : ℝ) + (1596997138638 : ℝ)*(9/20 : ℝ) + (-1242585837569 : ℝ)*(513/20 : ℝ) + (496825770735 : ℝ)*(4651/20 : ℝ) + (26984836368 : ℝ)*(2087 : ℝ) + (289678640008 : ℝ)*(2106 : ℝ) + (-124844173485 : ℝ)*(2761 : ℝ) = 0

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (395663614251 : ℝ) + (-395663614251 : ℝ) = 0

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  (-165077666665 : ℝ)*(15863/200 : ℝ) + (-877978708030 : ℝ)*(0 : ℝ) + (1596997138638 : ℝ)*(13019/1000 : ℝ) + (-1242585837569 : ℝ)*(2071/250 : ℝ) + (496825770735 : ℝ)*(28939/1000 : ℝ) + (26984836368 : ℝ)*(9893/200 : ℝ) + (289678640008 : ℝ)*(9893/200 : ℝ) + (-124844173485 : ℝ)*(15863/200 : ℝ) + (395663614251 : ℝ)*(457135172512816918443303473/900798950097682450074250 : ℝ) + (-395663614251 : ℝ)*(458529152565707759016165967/900798950097682450074250 : ℝ) = (61008183816996622731285677051552331481/3603195800390729800297000 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  (-11195865024 : ℝ) + (-578301168512 : ℝ) + (1147612476541 : ℝ) + (-1265641165969 : ℝ) + (668563217072 : ℝ) + (409615062452 : ℝ) + (-370652556560 : ℝ) = 0

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  (-11195865024 : ℝ)*(2700 : ℝ) + (-578301168512 : ℝ)*(-903/20 : ℝ) + (1147612476541 : ℝ)*(9/20 : ℝ) + (-1265641165969 : ℝ)*(501/20 : ℝ) + (668563217072 : ℝ)*(6097/20 : ℝ) + (409615062452 : ℝ)*(2087 : ℝ) + (-370652556560 : ℝ)*(2761 : ℝ) = 0

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  (580359243935 : ℝ) + (-580359243935 : ℝ) = 0

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  (-11195865024 : ℝ)*(15863/200 : ℝ) + (-578301168512 : ℝ)*(0 : ℝ) + (1147612476541 : ℝ)*(13019/1000 : ℝ) + (-1265641165969 : ℝ)*(2071/250 : ℝ) + (668563217072 : ℝ)*(35837/1000 : ℝ) + (409615062452 : ℝ)*(9893/200 : ℝ) + (-370652556560 : ℝ)*(15863/200 : ℝ) + (580359243935 : ℝ)*(457135172512816918443303473/900798950097682450074250 : ℝ) + (-580359243935 : ℝ)*(458529152565707759016165967/900798950097682450074250 : ℝ) = (63029605424574091059435938373272486839/3603195800390729800297000 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  (-1881728135355 : ℝ) + (2793653578439 : ℝ) + (-908946706066 : ℝ) + (13396421561 : ℝ) + (-16375158579 : ℝ) = 0

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  (-1881728135355 : ℝ)*(-921/20 : ℝ) + (2793653578439 : ℝ)*(13/20 : ℝ) + (-908946706066 : ℝ)*(1567/20 : ℝ) + (13396421561 : ℝ)*(2087 : ℝ) + (-16375158579 : ℝ)*(2761 : ℝ) = 0

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  (-1881728135355 : ℝ)*(0 : ℝ) + (2793653578439 : ℝ)*(13019/1000 : ℝ) + (-908946706066 : ℝ)*(6129/500 : ℝ) + (13396421561 : ℝ)*(9893/200 : ℝ) + (-16375158579 : ℝ)*(15863/200 : ℝ) = (24592565504561793/1000 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

theorem constraints : ((((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) ∧ ((claim5 ∧ (claim6 ∧ claim7)) ∧ (claim8 ∧ (claim9 ∧ claim10)))) ∧ (((claim11 ∧ claim12) ∧ (claim13 ∧ (claim14 ∧ claim15))) ∧ ((claim16 ∧ (claim17 ∧ claim18)) ∧ (claim19 ∧ (claim20 ∧ claim21))))) :=
  ⟨⟨⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩, ⟨⟨check5, ⟨check6, check7⟩⟩, ⟨check8, ⟨check9, check10⟩⟩⟩⟩, ⟨⟨⟨check11, check12⟩, ⟨check13, ⟨check14, check15⟩⟩⟩, ⟨⟨check16, ⟨check17, check18⟩⟩, ⟨check19, ⟨check20, check21⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms PredictLaw.change
#print axioms PredictLaw.observed
#print axioms PredictLaw.midpoint
#print axioms PredictLaw.bisect
#print axioms PredictLaw.offsets
#print axioms PredictLaw.contrast
#print axioms PredictLaw.bracket
#print axioms PredictLaw.triangle
#print axioms PredictLaw.cover
#print axioms PredictLaw.affine
#print axioms MixingLaw.schur
#print axioms MixingLaw.chord
#print axioms MixingLaw.endpoint
#print axioms MixingLaw.speed
#print axioms MixingLaw.velocity
#print axioms MixingLaw.product
#print axioms MixingLaw.box
#print axioms MixingLaw.absorb
#print axioms MixingLaw.separate
