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
  0≤(6421731/12500000:ℚ) ∧ (6421731/12500000:ℚ)≤1 ∧
  (59177/500000:ℚ)>(0:ℚ)

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  (-14265721/10000000000:ℚ)<0 ∧ (-557953/25000000:ℚ)<0 ∧
  0<(6499683/10000000:ℚ)

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  0<(810897/1000000:ℚ) ∧ (810897/1000000:ℚ)<(1:ℚ) ∧
  (51863571/50000000:ℚ)<(43315839/20000000:ℚ)

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  0<(573499/1000000:ℚ) ∧ (573499/1000000:ℚ)<(810897/1000000:ℚ) ∧
  (109522823/100000000:ℚ)<(1324707/625000:ℚ)

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  0<(279219/1000000:ℚ) ∧ (279219/1000000:ℚ)<(573499/1000000:ℚ) ∧
  (60062453/50000000:ℚ)<(203049741/100000000:ℚ)

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

def claim9 : Prop :=
  0<(891931/10000000:ℚ) ∧ (891931/10000000:ℚ)<(279219/1000000:ℚ) ∧
  (133212149/100000000:ℚ)<(47852799/25000000:ℚ)

private theorem check9 : claim9 := by
  unfold claim9
  decide +kernel

def claim10 : Prop :=
  0<(13323/625000:ℚ) ∧ (13323/625000:ℚ)<(891931/10000000:ℚ) ∧
  (72184241/50000000:ℚ)<(181026173/100000000:ℚ)

private theorem check10 : claim10 := by
  unfold claim10
  decide +kernel

def claim11 : Prop :=
  0<(652309/1000000000:ℚ) ∧ (652309/1000000000:ℚ)<(13323/625000:ℚ) ∧
  (39282707/25000000:ℚ)<(8434797/5000000:ℚ)

private theorem check11 : claim11 := by
  unfold claim11
  decide +kernel

def claim12 : Prop :=
  0<(257/12500000:ℚ) ∧ (257/12500000:ℚ)<(652309/1000000000:ℚ) ∧
  (40276553/25000000:ℚ)<(164762583/100000000:ℚ)

private theorem check12 : claim12 := by
  unfold claim12
  decide +kernel

def claim13 : Prop :=
  0<(13/20000000:ℚ) ∧ (13/20000000:ℚ)<(257/12500000:ℚ) ∧
  (162358383/100000000:ℚ)<(163514603/100000000:ℚ)

private theorem check13 : claim13 := by
  unfold claim13
  decide +kernel

def claim14 : Prop :=
  0<(26258719/25000000:ℚ) ∧
  0<(2211357/10000000:ℚ) ∧
  0<(296633/20000000:ℚ)

private theorem check14 : claim14 := by
  unfold claim14
  decide +kernel

def claim15 : Prop :=
  0<(27580813/25000000:ℚ) ∧
  0<(126713/625000:ℚ) ∧
  0<(1342927/100000000:ℚ)

private theorem check15 : claim15 := by
  unfold claim15
  decide +kernel

def claim16 : Prop :=
  0<(115877891/100000000:ℚ) ∧
  0<(929419/5000000:ℚ) ∧
  0<(30399/2500000:ℚ)

private theorem check16 : claim16 := by
  unfold claim16
  decide +kernel

def claim17 : Prop :=
  0<(121712199/100000000:ℚ) ∧
  0<(1704349/10000000:ℚ) ∧
  0<(68813/6250000:ℚ)

private theorem check17 : claim17 := by
  unfold claim17
  decide +kernel

def claim18 : Prop :=
  0<(63920129/50000000:ℚ) ∧
  0<(312551/2000000:ℚ) ∧
  0<(4984651/500000000:ℚ)

private theorem check18 : claim18 := by
  unfold claim18
  decide +kernel

def claim19 : Prop :=
  0<(134276857/100000000:ℚ) ∧
  0<(143297/1000000:ℚ) ∧
  0<(9026973/1000000000:ℚ)

private theorem check19 : claim19 := by
  unfold claim19
  decide +kernel

def claim20 : Prop :=
  0<(14103753/10000000:ℚ) ∧
  0<(657/5000:ℚ) ∧
  0<(8173763/1000000000:ℚ)

private theorem check20 : claim20 := by
  unfold claim20
  decide +kernel

def claim21 : Prop :=
  0<(29627719/20000000:ℚ) ∧
  0<(1204937/10000000:ℚ) ∧
  0<(740123/100000000:ℚ)

private theorem check21 : claim21 := by
  unfold claim21
  decide +kernel

def claim22 : Prop :=
  0<(15559719/10000000:ℚ) ∧
  0<(22099/200000:ℚ) ∧
  0<(6701737/1000000000:ℚ)

private theorem check22 : claim22 := by
  unfold claim22
  decide +kernel

def claim23 : Prop :=
  0<(32686263/20000000:ℚ) ∧
  0<(506639/5000000:ℚ) ∧
  0<(379273/62500000:ℚ)

private theorem check23 : claim23 := by
  unfold claim23
  decide +kernel

def claim24 : Prop :=
  0<(4291497/2500000:ℚ) ∧
  0<(2323061/25000000:ℚ) ∧
  0<(343429/62500000:ℚ)

private theorem check24 : claim24 := by
  unfold claim24
  decide +kernel

def claim25 : Prop :=
  0<(90151371/50000000:ℚ) ∧
  0<(340861/4000000:ℚ) ∧
  0<(2487781/500000000:ℚ)

private theorem check25 : claim25 := by
  unfold claim25
  decide +kernel

def claim26 : Prop :=
  0<(94690381/50000000:ℚ) ∧
  0<(1953697/25000000:ℚ) ∧
  0<(4505333/1000000000:ℚ)

private theorem check26 : claim26 := by
  unfold claim26
  decide +kernel

def claim27 : Prop :=
  0<(24864481/12500000:ℚ) ∧
  0<(1791673/25000000:ℚ) ∧
  0<(254971/62500000:ℚ)

private theorem check27 : claim27 := by
  unfold claim27
  decide +kernel

def claim28 : Prop :=
  0<(41786203/20000000:ℚ) ∧
  0<(6572349/100000000:ℚ) ∧
  0<(369397/100000000:ℚ)

private theorem check28 : claim28 := by
  unfold claim28
  decide +kernel

def claim29 : Prop :=
  0<(53413/20000:ℚ) ∧ (-193123/25000:ℚ)<0

private theorem check29 : claim29 := by
  unfold claim29
  decide +kernel

theorem constraints : ((((claim0 ∧ (claim1 ∧ claim2)) ∧ ((claim3 ∧ claim4) ∧ (claim5 ∧ claim6))) ∧ (((claim7 ∧ claim8) ∧ (claim9 ∧ claim10)) ∧ ((claim11 ∧ claim12) ∧ (claim13 ∧ claim14)))) ∧ (((claim15 ∧ (claim16 ∧ claim17)) ∧ ((claim18 ∧ claim19) ∧ (claim20 ∧ claim21))) ∧ (((claim22 ∧ claim23) ∧ (claim24 ∧ claim25)) ∧ ((claim26 ∧ claim27) ∧ (claim28 ∧ claim29))))) :=
  ⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨⟨check3, check4⟩, ⟨check5, check6⟩⟩⟩, ⟨⟨⟨check7, check8⟩, ⟨check9, check10⟩⟩, ⟨⟨check11, check12⟩, ⟨check13, check14⟩⟩⟩⟩, ⟨⟨⟨check15, ⟨check16, check17⟩⟩, ⟨⟨check18, check19⟩, ⟨check20, check21⟩⟩⟩, ⟨⟨⟨check22, check23⟩, ⟨check24, check25⟩⟩, ⟨⟨check26, check27⟩, ⟨check28, check29⟩⟩⟩⟩⟩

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
