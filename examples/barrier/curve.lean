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
  0<(81468363/50000000:ℚ) ∧
  0<(1018707/10000000:ℚ) ∧
  0<(6105653/1000000000:ℚ)

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  0<(984724031/1000000000:ℚ) ∧
  (984724031/1000000000:ℚ)<(1:ℚ) ∧
  0≤(513738477/1000000000:ℚ) ∧ (513738477/1000000000:ℚ)≤1 ∧
  (59177/500000:ℚ)>(0:ℚ)

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  0<(16939243/10000000:ℚ) ∧
  0<(9502671/100000000:ℚ) ∧
  0<(2821559/500000000:ℚ)

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  (1:ℚ)=(1:ℚ) ∧
  0≤(0:ℚ) ∧ (0:ℚ)≤1 ∧
  (6087/50000:ℚ)>(0:ℚ)

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  0<(84389973/50000000:ℚ) ∧
  0<(597781/6250000:ℚ) ∧
  0<(5684717/1000000000:ℚ)

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  0<(997162923/1000000000:ℚ) ∧
  (997162923/1000000000:ℚ)<(1:ℚ) ∧
  0≤(1/20:ℚ) ∧ (1/20:ℚ)≤1 ∧
  (119453/1000000:ℚ)>(0:ℚ)

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

def claim9 : Prop :=
  (984724031/1000000000:ℚ)<(997162923/1000000000:ℚ)

private theorem check9 : claim9 := by
  unfold claim9
  decide +kernel

def claim10 : Prop :=
  0<(168165809/100000000:ℚ) ∧
  0<(2406779/25000000:ℚ) ∧
  0<(5726889/1000000000:ℚ)

private theorem check10 : claim10 := by
  unfold claim10
  decide +kernel

def claim11 : Prop :=
  0<(994624569/1000000000:ℚ) ∧
  (994624569/1000000000:ℚ)<(1:ℚ) ∧
  0≤(1/10:ℚ) ∧ (1/10:ℚ)≤1 ∧
  (117603/1000000:ℚ)>(0:ℚ)

private theorem check11 : claim11 := by
  unfold claim11
  decide +kernel

def claim12 : Prop :=
  (984724031/1000000000:ℚ)<(994624569/1000000000:ℚ)

private theorem check12 : claim12 := by
  unfold claim12
  decide +kernel

def claim13 : Prop :=
  0<(41887353/25000000:ℚ) ∧
  0<(605663/6250000:ℚ) ∧
  0<(5769687/1000000000:ℚ)

private theorem check13 : claim13 := by
  unfold claim13
  decide +kernel

def claim14 : Prop :=
  0<(992380309/1000000000:ℚ) ∧
  (992380309/1000000000:ℚ)<(1:ℚ) ∧
  0≤(3/20:ℚ) ∧ (3/20:ℚ)≤1 ∧
  (4647/40000:ℚ)>(0:ℚ)

private theorem check14 : claim14 := by
  unfold claim14
  decide +kernel

def claim15 : Prop :=
  (984724031/1000000000:ℚ)<(992380309/1000000000:ℚ)

private theorem check15 : claim15 := by
  unfold claim15
  decide +kernel

def claim16 : Prop :=
  0<(166930137/100000000:ℚ) ∧
  0<(9755053/100000000:ℚ) ∧
  0<(5813167/1000000000:ℚ)

private theorem check16 : claim16 := by
  unfold claim16
  decide +kernel

def claim17 : Prop :=
  0<(990426573/1000000000:ℚ) ∧
  (990426573/1000000000:ℚ)<(1:ℚ) ∧
  0≤(1/5:ℚ) ∧ (1/5:ℚ)≤1 ∧
  (115161/1000000:ℚ)>(0:ℚ)

private theorem check17 : claim17 := by
  unfold claim17
  decide +kernel

def claim18 : Prop :=
  (984724031/1000000000:ℚ)<(990426573/1000000000:ℚ)

private theorem check18 : claim18 := by
  unfold claim18
  decide +kernel

def claim19 : Prop :=
  0<(166307349/100000000:ℚ) ∧
  0<(1227567/12500000:ℚ) ∧
  0<(1464347/250000000:ℚ)

private theorem check19 : claim19 := by
  unfold claim19
  decide +kernel

def claim20 : Prop :=
  0<(123595103/125000000:ℚ) ∧
  (123595103/125000000:ℚ)<(1:ℚ) ∧
  0≤(1/4:ℚ) ∧ (1/4:ℚ)≤1 ∧
  (28639/250000:ℚ)>(0:ℚ)

private theorem check20 : claim20 := by
  unfold claim20
  decide +kernel

def claim21 : Prop :=
  (984724031/1000000000:ℚ)<(123595103/125000000:ℚ)

private theorem check21 : claim21 := by
  unfold claim21
  decide +kernel

def claim22 : Prop :=
  0<(33136079/20000000:ℚ) ∧
  0<(9887149/100000000:ℚ) ∧
  0<(2951207/500000000:ℚ)

private theorem check22 : claim22 := by
  unfold claim22
  decide +kernel

def claim23 : Prop :=
  0<(61711347/62500000:ℚ) ∧
  (61711347/62500000:ℚ)<(1:ℚ) ∧
  0≤(3/10:ℚ) ∧ (3/10:ℚ)≤1 ∧
  (114361/1000000:ℚ)>(0:ℚ)

private theorem check23 : claim23 := by
  unfold claim23
  decide +kernel

def claim24 : Prop :=
  (984724031/1000000000:ℚ)<(61711347/62500000:ℚ)

private theorem check24 : claim24 := by
  unfold claim24
  decide +kernel

def claim25 : Prop :=
  0<(41262149/25000000:ℚ) ∧
  0<(2488747/25000000:ℚ) ∧
  0<(5948311/1000000000:ℚ)

private theorem check25 : claim25 := by
  unfold claim25
  decide +kernel

def claim26 : Prop :=
  0<(246572067/250000000:ℚ) ∧
  (246572067/250000000:ℚ)<(1:ℚ) ∧
  0≤(7/20:ℚ) ∧ (7/20:ℚ)≤1 ∧
  (5729/50000:ℚ)>(0:ℚ)

private theorem check26 : claim26 := by
  unfold claim26
  decide +kernel

def claim27 : Prop :=
  (984724031/1000000000:ℚ)<(246572067/250000000:ℚ)

private theorem check27 : claim27 := by
  unfold claim27
  decide +kernel

def claim28 : Prop :=
  0<(41102811/25000000:ℚ) ∧
  0<(62651/625000:ℚ) ∧
  0<(5995153/1000000000:ℚ)

private theorem check28 : claim28 := by
  unfold claim28
  decide +kernel

def claim29 : Prop :=
  0<(492740761/500000000:ℚ) ∧
  (492740761/500000000:ℚ)<(1:ℚ) ∧
  0≤(2/5:ℚ) ∧ (2/5:ℚ)≤1 ∧
  (115223/1000000:ℚ)>(0:ℚ)

private theorem check29 : claim29 := by
  unfold claim29
  decide +kernel

def claim30 : Prop :=
  (984724031/1000000000:ℚ)<(492740761/500000000:ℚ)

private theorem check30 : claim30 := by
  unfold claim30
  decide +kernel

def claim31 : Prop :=
  0<(81883799/50000000:ℚ) ∧
  0<(1009477/10000000:ℚ) ∧
  0<(3021509/500000000:ℚ)

private theorem check31 : claim31 := by
  unfold claim31
  decide +kernel

def claim32 : Prop :=
  0<(246240731/250000000:ℚ) ∧
  (246240731/250000000:ℚ)<(1:ℚ) ∧
  0≤(9/20:ℚ) ∧ (9/20:ℚ)≤1 ∧
  (23261/200000:ℚ)>(0:ℚ)

private theorem check32 : claim32 := by
  unfold claim32
  decide +kernel

def claim33 : Prop :=
  (984724031/1000000000:ℚ)<(246240731/250000000:ℚ)

private theorem check33 : claim33 := by
  unfold claim33
  decide +kernel

def claim34 : Prop :=
  0<(81558437/50000000:ℚ) ∧
  0<(508347/5000000:ℚ) ∧
  0<(6091991/1000000000:ℚ)

private theorem check34 : claim34 := by
  unfold claim34
  decide +kernel

def claim35 : Prop :=
  0<(61545949/62500000:ℚ) ∧
  (61545949/62500000:ℚ)<(1:ℚ) ∧
  0≤(1/2:ℚ) ∧ (1/2:ℚ)≤1 ∧
  (117847/1000000:ℚ)>(0:ℚ)

private theorem check35 : claim35 := by
  unfold claim35
  decide +kernel

def claim36 : Prop :=
  (984724031/1000000000:ℚ)<(61545949/62500000:ℚ)

private theorem check36 : claim36 := by
  unfold claim36
  decide +kernel

def claim37 : Prop :=
  0<(162458239/100000000:ℚ) ∧
  0<(512041/5000000:ℚ) ∧
  0<(1535541/250000000:ℚ)

private theorem check37 : claim37 := by
  unfold claim37
  decide +kernel

def claim38 : Prop :=
  0<(984802161/1000000000:ℚ) ∧
  (984802161/1000000000:ℚ)<(1:ℚ) ∧
  0≤(11/20:ℚ) ∧ (11/20:ℚ)≤1 ∧
  (29969/250000:ℚ)>(0:ℚ)

private theorem check38 : claim38 := by
  unfold claim38
  decide +kernel

def claim39 : Prop :=
  (984724031/1000000000:ℚ)<(984802161/1000000000:ℚ)

private theorem check39 : claim39 := by
  unfold claim39
  decide +kernel

def claim40 : Prop :=
  0<(32358161/20000000:ℚ) ∧
  0<(1031653/10000000:ℚ) ∧
  0<(6193639/1000000000:ℚ)

private theorem check40 : claim40 := by
  unfold claim40
  decide +kernel

def claim41 : Prop :=
  0<(492584469/500000000:ℚ) ∧
  (492584469/500000000:ℚ)<(1:ℚ) ∧
  0≤(3/5:ℚ) ∧ (3/5:ℚ)≤1 ∧
  (30607/250000:ℚ)>(0:ℚ)

private theorem check41 : claim41 := by
  unfold claim41
  decide +kernel

def claim42 : Prop :=
  (984724031/1000000000:ℚ)<(492584469/500000000:ℚ)

private theorem check42 : claim42 := by
  unfold claim42
  decide +kernel

def claim43 : Prop :=
  0<(161113619/100000000:ℚ) ∧
  0<(16241/156250:ℚ) ∧
  0<(249861/40000000:ℚ)

private theorem check43 : claim43 := by
  unfold claim43
  decide +kernel

def claim44 : Prop :=
  0<(492920951/500000000:ℚ) ∧
  (492920951/500000000:ℚ)<(1:ℚ) ∧
  0≤(13/20:ℚ) ∧ (13/20:ℚ)≤1 ∧
  (15693/125000:ℚ)>(0:ℚ)

private theorem check44 : claim44 := by
  unfold claim44
  decide +kernel

def claim45 : Prop :=
  (984724031/1000000000:ℚ)<(492920951/500000000:ℚ)

private theorem check45 : claim45 := by
  unfold claim45
  decide +kernel

def claim46 : Prop :=
  0<(3208513/2000000:ℚ) ∧
  0<(261853/2500000:ℚ) ∧
  0<(6300947/1000000000:ℚ)

private theorem check46 : claim46 := by
  unfold claim46
  decide +kernel

def claim47 : Prop :=
  0<(197365771/200000000:ℚ) ∧
  (197365771/200000000:ℚ)<(1:ℚ) ∧
  0≤(7/10:ℚ) ∧ (7/10:ℚ)≤1 ∧
  (129279/1000000:ℚ)>(0:ℚ)

private theorem check47 : claim47 := by
  unfold claim47
  decide +kernel

def claim48 : Prop :=
  (984724031/1000000000:ℚ)<(197365771/200000000:ℚ)

private theorem check48 : claim48 := by
  unfold claim48
  decide +kernel

def claim49 : Prop :=
  0<(79862891/50000000:ℚ) ∧
  0<(263909/2500000:ℚ) ∧
  0<(3178519/500000000:ℚ)

private theorem check49 : claim49 := by
  unfold claim49
  decide +kernel

def claim50 : Prop :=
  0<(494069573/500000000:ℚ) ∧
  (494069573/500000000:ℚ)<(1:ℚ) ∧
  0≤(3/4:ℚ) ∧ (3/4:ℚ)≤1 ∧
  (2089/15625:ℚ)>(0:ℚ)

private theorem check50 : claim50 := by
  unfold claim50
  decide +kernel

def claim51 : Prop :=
  (984724031/1000000000:ℚ)<(494069573/500000000:ℚ)

private theorem check51 : claim51 := by
  unfold claim51
  decide +kernel

def claim52 : Prop :=
  0<(79506397/50000000:ℚ) ∧
  0<(532059/5000000:ℚ) ∧
  0<(128299/20000000:ℚ)

private theorem check52 : claim52 := by
  unfold claim52
  decide +kernel

def claim53 : Prop :=
  0<(989783837/1000000000:ℚ) ∧
  (989783837/1000000000:ℚ)<(1:ℚ) ∧
  0≤(4/5:ℚ) ∧ (4/5:ℚ)≤1 ∧
  (1111/8000:ℚ)>(0:ℚ)

private theorem check53 : claim53 := by
  unfold claim53
  decide +kernel

def claim54 : Prop :=
  (984724031/1000000000:ℚ)<(989783837/1000000000:ℚ)

private theorem check54 : claim54 := by
  unfold claim54
  decide +kernel

def claim55 : Prop :=
  0<(158285347/100000000:ℚ) ∧
  0<(1072881/10000000:ℚ) ∧
  0<(6474851/1000000000:ℚ)

private theorem check55 : claim55 := by
  unfold claim55
  decide +kernel

def claim56 : Prop :=
  0<(495887947/500000000:ℚ) ∧
  (495887947/500000000:ℚ)<(1:ℚ) ∧
  0≤(17/20:ℚ) ∧ (17/20:ℚ)≤1 ∧
  (9057/62500:ℚ)>(0:ℚ)

private theorem check56 : claim56 := by
  unfold claim56
  decide +kernel

def claim57 : Prop :=
  (984724031/1000000000:ℚ)<(495887947/500000000:ℚ)

private theorem check57 : claim57 := by
  unfold claim57
  decide +kernel

def claim58 : Prop :=
  0<(3938549/2500000:ℚ) ∧
  0<(1081953/10000000:ℚ) ∧
  0<(6536931/1000000000:ℚ)

private theorem check58 : claim58 := by
  unfold claim58
  decide +kernel

def claim59 : Prop :=
  0<(994130433/1000000000:ℚ) ∧
  (994130433/1000000000:ℚ)<(1:ℚ) ∧
  0≤(9/10:ℚ) ∧ (9/10:ℚ)≤1 ∧
  (37981/250000:ℚ)>(0:ℚ)

private theorem check59 : claim59 := by
  unfold claim59
  decide +kernel

def claim60 : Prop :=
  (984724031/1000000000:ℚ)<(994130433/1000000000:ℚ)

private theorem check60 : claim60 := by
  unfold claim60
  decide +kernel

def claim61 : Prop :=
  0<(156780989/100000000:ℚ) ∧
  0<(1091363/10000000:ℚ) ∧
  0<(3300701/500000000:ℚ)

private theorem check61 : claim61 := by
  unfold claim61
  decide +kernel

def claim62 : Prop :=
  0<(498432507/500000000:ℚ) ∧
  (498432507/500000000:ℚ)<(1:ℚ) ∧
  0≤(19/20:ℚ) ∧ (19/20:ℚ)≤1 ∧
  (80027/500000:ℚ)>(0:ℚ)

private theorem check62 : claim62 := by
  unfold claim62
  decide +kernel

def claim63 : Prop :=
  (984724031/1000000000:ℚ)<(498432507/500000000:ℚ)

private theorem check63 : claim63 := by
  unfold claim63
  decide +kernel

def claim64 : Prop :=
  0<(31200119/20000000:ℚ) ∧
  0<(220229/2000000:ℚ) ∧
  0<(6668509/1000000000:ℚ)

private theorem check64 : claim64 := by
  unfold claim64
  decide +kernel

def claim65 : Prop :=
  0≤(1:ℚ) ∧ (1:ℚ)≤1 ∧
  (4237/25000:ℚ)>(0:ℚ)

private theorem check65 : claim65 := by
  unfold claim65
  decide +kernel

theorem constraints : ((((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ claim7))) ∧ (((claim8 ∧ claim9) ∧ (claim10 ∧ claim11)) ∧ ((claim12 ∧ claim13) ∧ (claim14 ∧ claim15)))) ∧ ((((claim16 ∧ claim17) ∧ (claim18 ∧ claim19)) ∧ ((claim20 ∧ claim21) ∧ (claim22 ∧ claim23))) ∧ (((claim24 ∧ claim25) ∧ (claim26 ∧ claim27)) ∧ ((claim28 ∧ claim29) ∧ (claim30 ∧ (claim31 ∧ claim32)))))) ∧ (((((claim33 ∧ claim34) ∧ (claim35 ∧ claim36)) ∧ ((claim37 ∧ claim38) ∧ (claim39 ∧ claim40))) ∧ (((claim41 ∧ claim42) ∧ (claim43 ∧ claim44)) ∧ ((claim45 ∧ claim46) ∧ (claim47 ∧ claim48)))) ∧ ((((claim49 ∧ claim50) ∧ (claim51 ∧ claim52)) ∧ ((claim53 ∧ claim54) ∧ (claim55 ∧ claim56))) ∧ (((claim57 ∧ claim58) ∧ (claim59 ∧ claim60)) ∧ ((claim61 ∧ claim62) ∧ (claim63 ∧ (claim64 ∧ claim65))))))) :=
  ⟨⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, check7⟩⟩⟩, ⟨⟨⟨check8, check9⟩, ⟨check10, check11⟩⟩, ⟨⟨check12, check13⟩, ⟨check14, check15⟩⟩⟩⟩, ⟨⟨⟨⟨check16, check17⟩, ⟨check18, check19⟩⟩, ⟨⟨check20, check21⟩, ⟨check22, check23⟩⟩⟩, ⟨⟨⟨check24, check25⟩, ⟨check26, check27⟩⟩, ⟨⟨check28, check29⟩, ⟨check30, ⟨check31, check32⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check33, check34⟩, ⟨check35, check36⟩⟩, ⟨⟨check37, check38⟩, ⟨check39, check40⟩⟩⟩, ⟨⟨⟨check41, check42⟩, ⟨check43, check44⟩⟩, ⟨⟨check45, check46⟩, ⟨check47, check48⟩⟩⟩⟩, ⟨⟨⟨⟨check49, check50⟩, ⟨check51, check52⟩⟩, ⟨⟨check53, check54⟩, ⟨check55, check56⟩⟩⟩, ⟨⟨⟨check57, check58⟩, ⟨check59, check60⟩⟩, ⟨⟨check61, check62⟩, ⟨check63, ⟨check64, check65⟩⟩⟩⟩⟩⟩⟩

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
