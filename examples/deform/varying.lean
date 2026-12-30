-- Analytic expansion, lattice tail, input enumeration and interval construction are external.
-- Check the integer reduction, projected power sums and interval endpoint comparisons.
import PhysicsCAS.Deform

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

def claim0 : Prop :=
  462 = 462 ∧ 30≤30 ∧ 30≤462 ∧
  (-3/5:ℚ)≤(-1/2:ℚ)

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  (-4/5:ℚ)<(-3/5:ℚ)

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  (-1/2:ℚ)<(-4/15:ℚ)

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  30 = 30 ∧ 3≤3 ∧ 3≤30 ∧
  (34/5:ℚ)≤(7:ℚ)

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  (544225739706908452507718975400943/100000000000000000000000000000000:ℚ)<(34/5:ℚ)

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  (7:ℚ)<(834654541610749360509608836974851/100000000000000000000000000000000:ℚ)

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  3 = 3 ∧ 1≤1 ∧ 1≤3 ∧
  (13/5:ℚ)≤(29/10:ℚ)

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  (-535958576179488287292486638100527/100000000000000000000000000000000:ℚ)<(13/5:ℚ)

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  1≤1 ∧ 1=1

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

def claim9 : Prop :=
  ((-2/3:ℚ)^1+(0:ℚ)^1+(1/3:ℚ)^1+(1/3:ℚ)^1+(2/3:ℚ)^1)=(2/3:ℚ) ∧
  (-8/15:ℚ)≤(-8/15:ℚ)

private theorem check9 : claim9 := by
  unfold claim9
  decide +kernel

def claim10 : Prop :=
  (-3/5:ℚ)≤(-8/15:ℚ) ∧ (-8/15:ℚ)≤(-1/2:ℚ)

private theorem check10 : claim10 := by
  unfold claim10
  decide +kernel

def claim11 : Prop :=
  ((-2/3:ℚ)^2+(0:ℚ)^2+(1/3:ℚ)^2+(1/3:ℚ)^2+(2/3:ℚ)^2)=(10/9:ℚ) ∧
  (343936572854038634244650378206301/50000000000000000000000000000000:ℚ)≤(172755549504607465372553790409143/25000000000000000000000000000000:ℚ)

private theorem check11 : claim11 := by
  unfold claim11
  decide +kernel

def claim12 : Prop :=
  (34/5:ℚ)≤(343936572854038634244650378206301/50000000000000000000000000000000:ℚ) ∧ (172755549504607465372553790409143/25000000000000000000000000000000:ℚ)≤(7:ℚ)

private theorem check12 : claim12 := by
  unfold claim12
  decide +kernel

def claim13 : Prop :=
  ((-2/3:ℚ)^3+(0:ℚ)^3+(1/3:ℚ)^3+(1/3:ℚ)^3+(2/3:ℚ)^3)=(2/27:ℚ) ∧
  (268662290704066150345749730981863/100000000000000000000000000000000:ℚ)≤(140939705384635241966508417501287/50000000000000000000000000000000:ℚ)

private theorem check13 : claim13 := by
  unfold claim13
  decide +kernel

def claim14 : Prop :=
  (13/5:ℚ)≤(268662290704066150345749730981863/100000000000000000000000000000000:ℚ) ∧ (140939705384635241966508417501287/50000000000000000000000000000000:ℚ)≤(29/10:ℚ)

private theorem check14 : claim14 := by
  unfold claim14
  decide +kernel

theorem constraints : (((claim0 ∧ (claim1 ∧ claim2)) ∧ ((claim3 ∧ claim4) ∧ (claim5 ∧ claim6))) ∧ (((claim7 ∧ claim8) ∧ (claim9 ∧ claim10)) ∧ ((claim11 ∧ claim12) ∧ (claim13 ∧ claim14)))) :=
  ⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨⟨check3, check4⟩, ⟨check5, check6⟩⟩⟩, ⟨⟨⟨check7, check8⟩, ⟨check9, check10⟩⟩, ⟨⟨check11, check12⟩, ⟨check13, check14⟩⟩⟩⟩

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
