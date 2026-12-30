-- Analytic expansion, lattice tail, input enumeration and interval construction are external.
-- Check the integer reduction, projected power sums and interval endpoint comparisons.
import PhysicsCAS.Deform

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

def claim0 : Prop :=
  74613 = 74613 ∧ 2137≤2137 ∧ 2137≤74613 ∧
  (0:ℚ)≤(0:ℚ)

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  (-1/12:ℚ)<(0:ℚ)

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  (0:ℚ)<(1/12:ℚ)

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  2137 = 2137 ∧ 12≤12 ∧ 12≤2137 ∧
  (211/10:ℚ)≤(213/10:ℚ)

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  (420465454121680188632675975252847/20000000000000000000000000000000:ℚ)<(211/10:ℚ)

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  (213/10:ℚ)<(2141594357318544442645360202659763/100000000000000000000000000000000:ℚ)

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  12 = 12 ∧ 2≤2 ∧ 2≤12 ∧
  (-1/10:ℚ)≤(1/10:ℚ)

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  (-36136038673052353937225331620181/25000000000000000000000000000000:ℚ)<(-1/10:ℚ)

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  (1/10:ℚ)<(36136038673052353937225331620181/25000000000000000000000000000000:ℚ)

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

def claim9 : Prop :=
  2 = 2 ∧ 2≤2 ∧ 2≤2 ∧
  (269/2:ℚ)≤(135:ℚ)

private theorem check9 : claim9 := by
  unfold claim9
  decide +kernel

def claim10 : Prop :=
  (-1/2:ℚ)≤(1/2:ℚ)

private theorem check10 : claim10 := by
  unfold claim10
  decide +kernel

def claim11 : Prop :=
  2 = 2 ∧ 1≤1 ∧ 1≤2 ∧
  (789/2:ℚ)≤(1983/5:ℚ)

private theorem check11 : claim11 := by
  unfold claim11
  decide +kernel

def claim12 : Prop :=
  (33771741526799493368250631298425009/100000000000000000000000000000000:ℚ)<(789/2:ℚ)

private theorem check12 : claim12 := by
  unfold claim12
  decide +kernel

def claim13 : Prop :=
  1≤1 ∧ 1=1

private theorem check13 : claim13 := by
  unfold claim13
  decide +kernel

def claim14 : Prop :=
  ((-1:ℚ)^1+(-5/8:ℚ)^1+(-3/8:ℚ)^1+(3/8:ℚ)^1+(5/8:ℚ)^1+(1:ℚ)^1)=(0:ℚ)

private theorem check14 : claim14 := by
  unfold claim14
  decide +kernel

def claim15 : Prop :=
  (0:ℚ)≤(0:ℚ) ∧ (0:ℚ)≤(0:ℚ)

private theorem check15 : claim15 := by
  unfold claim15
  decide +kernel

def claim16 : Prop :=
  ((-1:ℚ)^2+(-5/8:ℚ)^2+(-3/8:ℚ)^2+(3/8:ℚ)^2+(5/8:ℚ)^2+(1:ℚ)^2)=(49/16:ℚ) ∧
  (1059971402034781137262504904968153/50000000000000000000000000000000:ℚ)≤(2123981060907328892601058679967371/100000000000000000000000000000000:ℚ)

private theorem check16 : claim16 := by
  unfold claim16
  decide +kernel

def claim17 : Prop :=
  (211/10:ℚ)≤(1059971402034781137262504904968153/50000000000000000000000000000000:ℚ) ∧ (2123981060907328892601058679967371/100000000000000000000000000000000:ℚ)≤(213/10:ℚ)

private theorem check17 : claim17 := by
  unfold claim17
  decide +kernel

def claim18 : Prop :=
  ((-1:ℚ)^3+(-5/8:ℚ)^3+(-3/8:ℚ)^3+(3/8:ℚ)^3+(5/8:ℚ)^3+(1:ℚ)^3)=(0:ℚ) ∧
  (-246150351364171658406360106017433/3200000000000000000000000000000000:ℚ)≤(246150351364171658406360106017433/3200000000000000000000000000000000:ℚ)

private theorem check18 : claim18 := by
  unfold claim18
  decide +kernel

def claim19 : Prop :=
  (-1/10:ℚ)≤(-246150351364171658406360106017433/3200000000000000000000000000000000:ℚ) ∧ (246150351364171658406360106017433/3200000000000000000000000000000000:ℚ)≤(1/10:ℚ)

private theorem check19 : claim19 := by
  unfold claim19
  decide +kernel

def claim20 : Prop :=
  ((-1:ℚ)^4+(-5/8:ℚ)^4+(-3/8:ℚ)^4+(3/8:ℚ)^4+(5/8:ℚ)^4+(1:ℚ)^4)=(2401/1024:ℚ) ∧
  (13454359836724691585890558833708973/100000000000000000000000000000000:ℚ)≤(3374966927838858823324248779215523/25000000000000000000000000000000:ℚ)

private theorem check20 : claim20 := by
  unfold claim20
  decide +kernel

def claim21 : Prop :=
  (269/2:ℚ)≤(13454359836724691585890558833708973/100000000000000000000000000000000:ℚ) ∧ (3374966927838858823324248779215523/25000000000000000000000000000000:ℚ)≤(135:ℚ)

private theorem check21 : claim21 := by
  unfold claim21
  decide +kernel

def claim22 : Prop :=
  ((-1:ℚ)^5+(-5/8:ℚ)^5+(-3/8:ℚ)^5+(3/8:ℚ)^5+(5/8:ℚ)^5+(1:ℚ)^5)=(0:ℚ) ∧
  (-196536234359334729733582580900217/400000000000000000000000000000000:ℚ)≤(196536234359334729733582580900217/400000000000000000000000000000000:ℚ)

private theorem check22 : claim22 := by
  unfold claim22
  decide +kernel

def claim23 : Prop :=
  (-1/2:ℚ)≤(-196536234359334729733582580900217/400000000000000000000000000000000:ℚ) ∧ (196536234359334729733582580900217/400000000000000000000000000000000:ℚ)≤(1/2:ℚ)

private theorem check23 : claim23 := by
  unfold claim23
  decide +kernel

def claim24 : Prop :=
  ((-1:ℚ)^6+(-5/8:ℚ)^6+(-3/8:ℚ)^6+(3/8:ℚ)^6+(5/8:ℚ)^6+(1:ℚ)^6)=(139249/65536:ℚ) ∧
  (19729505024044504450166468634260881/50000000000000000000000000000000:ℚ)≤(4957452901032415908075631076544131/12500000000000000000000000000000:ℚ)

private theorem check24 : claim24 := by
  unfold claim24
  decide +kernel

def claim25 : Prop :=
  (789/2:ℚ)≤(19729505024044504450166468634260881/50000000000000000000000000000000:ℚ) ∧ (4957452901032415908075631076544131/12500000000000000000000000000000:ℚ)≤(1983/5:ℚ)

private theorem check25 : claim25 := by
  unfold claim25
  decide +kernel

theorem constraints : ((((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ ((claim9 ∧ claim10) ∧ (claim11 ∧ claim12)))) ∧ (((claim13 ∧ (claim14 ∧ claim15)) ∧ (claim16 ∧ (claim17 ∧ claim18))) ∧ ((claim19 ∧ (claim20 ∧ claim21)) ∧ ((claim22 ∧ claim23) ∧ (claim24 ∧ claim25))))) :=
  ⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨⟨check9, check10⟩, ⟨check11, check12⟩⟩⟩⟩, ⟨⟨⟨check13, ⟨check14, check15⟩⟩, ⟨check16, ⟨check17, check18⟩⟩⟩, ⟨⟨check19, ⟨check20, check21⟩⟩, ⟨⟨check22, check23⟩, ⟨check24, check25⟩⟩⟩⟩⟩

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
