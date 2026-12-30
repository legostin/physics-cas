-- Rational comparisons of printed diagnostics. No formal enclosure of floating-point data.
import PhysicsCAS.Barrier

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

def claim0 : Prop :=
  0<(1:ℚ) ∧
  0<(1206053/5000000:ℚ) ∧
  0<(1638067/100000000:ℚ)

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  0<(219450433/100000000:ℚ) ∧
  0<(75341/1250000:ℚ) ∧
  0<(334483/100000000:ℚ)

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  0<(21097447/1000000000:ℚ) ∧ (-8165101/2000000000:ℚ)<0 ∧
  0<(251710239/250000000000:ℚ) ∧
  1<(1015510103/1000000000:ℚ) ∧
  (-20447969/200000000000000000000000000000000000000:ℚ)<0 ∧ (-468581823/10000000000000:ℚ)<0 ∧
  (78452363/25000000000000000000000000000000000000000000:ℚ)=(78452363/25000000000000000000000000000000000000000000:ℚ) ∧ 0<(78452363/25000000000000000000000000000000000000000000:ℚ)

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  0<(81558437/50000000:ℚ) ∧
  0<(508347/5000000:ℚ) ∧
  0<(6091991/1000000000:ℚ)

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  0<(61545949/62500000:ℚ) ∧
  (61545949/62500000:ℚ)<(1:ℚ) ∧
  0≤(1/2:ℚ) ∧ (1/2:ℚ)≤1 ∧
  (117847/1000000:ℚ)>(0:ℚ)

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  (-4441/3125000:ℚ)<0 ∧ (-2232599/100000000:ℚ)<0 ∧
  0<(6461429/10000000:ℚ)

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  0<(810191/1000000:ℚ) ∧ (810191/1000000:ℚ)<(1:ℚ) ∧
  (51878527/50000000:ℚ)<(216593629/100000000:ℚ)

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  0<(114469/200000:ℚ) ∧ (114469/200000:ℚ)<(810191/1000000:ℚ) ∧
  (109592209/100000000:ℚ)<(105994873/50000000:ℚ)

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  0<(278219/1000000:ℚ) ∧ (278219/1000000:ℚ)<(114469/200000:ℚ) ∧
  (6012417/5000000:ℚ)<(25390657/12500000:ℚ)

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

def claim9 : Prop :=
  0<(887611/10000000:ℚ) ∧ (887611/10000000:ℚ)<(278219/1000000:ℚ) ∧
  (133376701/100000000:ℚ)<(38305909/20000000:ℚ)

private theorem check9 : claim9 := by
  unfold claim9
  decide +kernel

def claim10 : Prop :=
  0<(211997/10000000:ℚ) ∧ (211997/10000000:ℚ)<(887611/10000000:ℚ) ∧
  (144550137/100000000:ℚ)<(18117453/10000000:ℚ)

private theorem check10 : claim10 := by
  unfold claim10
  decide +kernel

def claim11 : Prop :=
  0<(129699/200000000:ℚ) ∧ (129699/200000000:ℚ)<(211997/10000000:ℚ) ∧
  (31463021/20000000:ℚ)<(21108621/12500000:ℚ)

private theorem check11 : claim11 := by
  unfold claim11
  decide +kernel

def claim12 : Prop :=
  0<(511/25000000:ℚ) ∧ (511/25000000:ℚ)<(129699/200000000:ℚ) ∧
  (20161/12500:ℚ)<(164940793/100000000:ℚ)

private theorem check12 : claim12 := by
  unfold claim12
  decide +kernel

def claim13 : Prop :=
  0<(3231/5000000000:ℚ) ∧ (3231/5000000000:ℚ)<(511/25000000:ℚ) ∧
  (162539083/100000000:ℚ)<(16369417/10000000:ℚ)

private theorem check13 : claim13 := by
  unfold claim13
  decide +kernel

def claim14 : Prop :=
  0<(26692221/25000000:ℚ) ∧
  0<(537057/2500000:ℚ) ∧
  0<(717429/50000000:ℚ)

private theorem check14 : claim14 := by
  unfold claim14
  decide +kernel

def claim15 : Prop :=
  0<(56997973/50000000:ℚ) ∧
  0<(191337/1000000:ℚ) ∧
  0<(1256883/100000000:ℚ)

private theorem check15 : claim15 := by
  unfold claim15
  decide +kernel

def claim16 : Prop :=
  0<(121712199/100000000:ℚ) ∧
  0<(1704311/10000000:ℚ) ∧
  0<(550501/50000000:ℚ)

private theorem check16 : claim16 := by
  unfold claim16
  decide +kernel

def claim17 : Prop :=
  0<(129950757/100000000:ℚ) ∧
  0<(1518191/10000000:ℚ) ∧
  0<(75349/7812500:ℚ)

private theorem check17 : claim17 := by
  unfold claim17
  decide +kernel

def claim18 : Prop :=
  0<(138746973/100000000:ℚ) ∧
  0<(169059/1250000:ℚ) ∧
  0<(8448743/1000000000:ℚ)

private theorem check18 : claim18 := by
  unfold claim18
  decide +kernel

def claim19 : Prop :=
  0<(29627719/20000000:ℚ) ∧
  0<(12049/100000:ℚ) ∧
  0<(925147/125000000:ℚ)

private theorem check19 : claim19 := by
  unfold claim19
  decide +kernel

def claim20 : Prop :=
  0<(6326637/4000000:ℚ) ∧
  0<(16773/156250:ℚ) ∧
  0<(3241771/500000000:ℚ)

private theorem check20 : claim20 := by
  unfold claim20
  decide +kernel

def claim21 : Prop :=
  0<(168871993/100000000:ℚ) ∧
  0<(9564099/100000000:ℚ) ∧
  0<(1135941/200000000:ℚ)

private theorem check21 : claim21 := by
  unfold claim21
  decide +kernel

def claim22 : Prop :=
  0<(90151371/50000000:ℚ) ∧
  0<(532583/6250000:ℚ) ∧
  0<(995107/200000000:ℚ)

private theorem check22 : claim22 := by
  unfold claim22
  decide +kernel

def claim23 : Prop :=
  0<(96253613/50000000:ℚ) ∧
  0<(7592361/100000000:ℚ) ∧
  0<(2179331/500000000:ℚ)

private theorem check23 : claim23 := by
  unfold claim23
  decide +kernel

def claim24 : Prop :=
  0<(25692227/12500000:ℚ) ∧
  0<(6764713/100000000:ℚ) ∧
  0<(238641/62500000:ℚ)

private theorem check24 : claim24 := by
  unfold claim24
  decide +kernel

def claim25 : Prop :=
  0<(132401/50000:ℚ) ∧ (-97059/12500:ℚ)<0

private theorem check25 : claim25 := by
  unfold claim25
  decide +kernel

theorem constraints : ((((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ ((claim9 ∧ claim10) ∧ (claim11 ∧ claim12)))) ∧ (((claim13 ∧ (claim14 ∧ claim15)) ∧ (claim16 ∧ (claim17 ∧ claim18))) ∧ ((claim19 ∧ (claim20 ∧ claim21)) ∧ ((claim22 ∧ claim23) ∧ (claim24 ∧ claim25))))) :=
  ⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨⟨check9, check10⟩, ⟨check11, check12⟩⟩⟩⟩, ⟨⟨⟨check13, ⟨check14, check15⟩⟩, ⟨check16, ⟨check17, check18⟩⟩⟩, ⟨⟨check19, ⟨check20, check21⟩⟩, ⟨⟨check22, check23⟩, ⟨check24, check25⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Barrier.positive
#print axioms Barrier.equality
#print axioms Barrier.control
#print axioms Barrier.profile
#print axioms Barrier.slack
#print axioms Barrier.envelope
#print axioms Barrier.turning
#print axioms Barrier.sensitivity
#print axioms Barrier.normal
