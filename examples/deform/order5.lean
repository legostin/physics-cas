-- Analytic expansion, lattice tail, input enumeration and interval construction are external.
-- Check the integer reduction, projected power sums and interval endpoint comparisons.
import PhysicsCAS.Deform

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

def claim0 : Prop :=
  33649 = 33649 ∧ 967≤967 ∧ 967≤33649 ∧
  (0:ℚ)≤(0:ℚ)

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  (-4/45:ℚ)<(0:ℚ)

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  (0:ℚ)<(4/45:ℚ)

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  967 = 967 ∧ 4≤4 ∧ 4≤967 ∧
  (179/10:ℚ)≤(18:ℚ)

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  (1779404484891635111180964293806403/100000000000000000000000000000000:ℚ)<(179/10:ℚ)

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  (18:ℚ)<(361753554573779152724128048060429/20000000000000000000000000000000:ℚ)

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  4 = 4 ∧ 2≤2 ∧ 2≤4 ∧
  (-1/10:ℚ)≤(1/10:ℚ)

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  (-135744248034599290378310965515203/10000000000000000000000000000000:ℚ)<(-1/10:ℚ)

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  (1/10:ℚ)<(135744248034599290378310965515203/10000000000000000000000000000000:ℚ)

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

def claim9 : Prop :=
  2 = 2 ∧ 2≤2 ∧ 2≤2 ∧
  (933/10:ℚ)≤(937/10:ℚ)

private theorem check9 : claim9 := by
  unfold claim9
  decide +kernel

def claim10 : Prop :=
  2 = 2 ∧ 1≤1 ∧ 1≤2 ∧
  (77/5:ℚ)≤(161/10:ℚ)

private theorem check10 : claim10 := by
  unfold claim10
  decide +kernel

def claim11 : Prop :=
  (-38585991935545390278304232185493/2500000000000000000000000000000:ℚ)<(77/5:ℚ)

private theorem check11 : claim11 := by
  unfold claim11
  decide +kernel

def claim12 : Prop :=
  1≤1 ∧ 1=1

private theorem check12 : claim12 := by
  unfold claim12
  decide +kernel

def claim13 : Prop :=
  ((-1:ℚ)^1+(-5/9:ℚ)^1+(-1/9:ℚ)^1+(7/9:ℚ)^1+(8/9:ℚ)^1)=(0:ℚ)

private theorem check13 : claim13 := by
  unfold claim13
  decide +kernel

def claim14 : Prop :=
  (0:ℚ)≤(0:ℚ) ∧ (0:ℚ)≤(0:ℚ)

private theorem check14 : claim14 := by
  unfold claim14
  decide +kernel

def claim15 : Prop :=
  ((-1:ℚ)^2+(-5/9:ℚ)^2+(-1/9:ℚ)^2+(7/9:ℚ)^2+(8/9:ℚ)^2)=(220/81:ℚ) ∧
  (1792458728879709975618383786906339/100000000000000000000000000000000:ℚ)≤(1795715202481804156623463870054807/100000000000000000000000000000000:ℚ)

private theorem check15 : claim15 := by
  unfold claim15
  decide +kernel

def claim16 : Prop :=
  (179/10:ℚ)≤(1792458728879709975618383786906339/100000000000000000000000000000000:ℚ) ∧ (1795715202481804156623463870054807/100000000000000000000000000000000:ℚ)≤(18:ℚ)

private theorem check16 : claim16 := by
  unfold claim16
  decide +kernel

def claim17 : Prop :=
  ((-1:ℚ)^3+(-5/9:ℚ)^3+(-1/9:ℚ)^3+(7/9:ℚ)^3+(8/9:ℚ)^3)=(0:ℚ) ∧
  (-22277928023283735797333346901777/400000000000000000000000000000000:ℚ)≤(22277928023283735797333346901777/400000000000000000000000000000000:ℚ)

private theorem check17 : claim17 := by
  unfold claim17
  decide +kernel

def claim18 : Prop :=
  (-1/10:ℚ)≤(-22277928023283735797333346901777/400000000000000000000000000000000:ℚ) ∧ (22277928023283735797333346901777/400000000000000000000000000000000:ℚ)≤(1/10:ℚ)

private theorem check18 : claim18 := by
  unfold claim18
  decide +kernel

def claim19 : Prop :=
  ((-1:ℚ)^4+(-5/9:ℚ)^4+(-1/9:ℚ)^4+(7/9:ℚ)^4+(8/9:ℚ)^4)=(13684/6561:ℚ) ∧
  (2334272734302665036885381462002187/25000000000000000000000000000000:ℚ)≤(585424870620023131654035004128371/6250000000000000000000000000000:ℚ)

private theorem check19 : claim19 := by
  unfold claim19
  decide +kernel

def claim20 : Prop :=
  (933/10:ℚ)≤(2334272734302665036885381462002187/25000000000000000000000000000000:ℚ) ∧ (585424870620023131654035004128371/6250000000000000000000000000000:ℚ)≤(937/10:ℚ)

private theorem check20 : claim20 := by
  unfold claim20
  decide +kernel

def claim21 : Prop :=
  ((-1:ℚ)^5+(-5/9:ℚ)^5+(-1/9:ℚ)^5+(7/9:ℚ)^5+(8/9:ℚ)^5)=(-1400/6561:ℚ) ∧
  (38585991935545390278304232185493/2500000000000000000000000000000:ℚ)≤(1602787583198165356874029851950733/100000000000000000000000000000000:ℚ)

private theorem check21 : claim21 := by
  unfold claim21
  decide +kernel

def claim22 : Prop :=
  (77/5:ℚ)≤(38585991935545390278304232185493/2500000000000000000000000000000:ℚ) ∧ (1602787583198165356874029851950733/100000000000000000000000000000000:ℚ)≤(161/10:ℚ)

private theorem check22 : claim22 := by
  unfold claim22
  decide +kernel

theorem constraints : ((((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) ∧ ((claim5 ∧ (claim6 ∧ claim7)) ∧ (claim8 ∧ (claim9 ∧ claim10)))) ∧ (((claim11 ∧ (claim12 ∧ claim13)) ∧ (claim14 ∧ (claim15 ∧ claim16))) ∧ ((claim17 ∧ (claim18 ∧ claim19)) ∧ (claim20 ∧ (claim21 ∧ claim22))))) :=
  ⟨⟨⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩, ⟨⟨check5, ⟨check6, check7⟩⟩, ⟨check8, ⟨check9, check10⟩⟩⟩⟩, ⟨⟨⟨check11, ⟨check12, check13⟩⟩, ⟨check14, ⟨check15, check16⟩⟩⟩, ⟨⟨check17, ⟨check18, check19⟩⟩, ⟨check20, ⟨check21, check22⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms SortedMoments.stability
#print axioms DeformLaw.roots
#print axioms DeformLaw.recover
#print axioms DeformLaw.gram
#print axioms DeformLaw.probes
#print axioms DeformLaw.mask
#print axioms DeformLaw.primitive
#print axioms DeformLaw.leading
#print axioms DeformLaw.disk
#print axioms DeformLaw.real_part
#print axioms DeformLaw.cauchy
#print axioms DeformLaw.endpoints
#print axioms DeformLaw.wall_step
#print axioms DeformLaw.count_zeros
#print axioms DeformLaw.short_ratio
#print axioms DeformLaw.shell_step
#print axioms DeformLaw.barrier
#print axioms DeformLaw.high_step
#print axioms DeformLaw.high_tail
#print axioms DeformLaw.wall_seed
#print axioms DeformLaw.large
#print axioms DeformLaw.Tables.contributions
#print axioms DeformLaw.Tables.errors
#print axioms DeformLaw.Tables.mark
#print axioms DeformLaw.PolygonPair.offset
#print axioms DeformLaw.PolygonPair.separation
