-- Analytic expansion, lattice tail, input enumeration and interval construction are external.
-- Check the integer reduction, projected power sums and interval endpoint comparisons.
import PhysicsCAS.Deform

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

def claim0 : Prop :=
  1≤1 ∧ 1≤3 ∧
  (-4/3:ℚ) ≤ (-4/3:ℚ) ∧
  (-4/3:ℚ)<0

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  (-4/3:ℚ) = (-4/3:ℚ) ∧ 3*(-4/3:ℚ) = -4

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  0<(1:ℚ)

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  ((0:ℚ)^1+(1:ℚ)^1+(2:ℚ)^1) - ((0:ℚ)^1+(0:ℚ)^1+(2:ℚ)^1) = (1:ℚ)

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  0 < (-66666666666666666666666666666667/50000000000000000000000000000000:ℚ)*(-133333333333333333333333333333333/100000000000000000000000000000000:ℚ)

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  (-66666666666666666666666666666667/50000000000000000000000000000000:ℚ)≤(1:ℚ)*(-4/3:ℚ) ∧ (1:ℚ)*(-4/3:ℚ)≤(-133333333333333333333333333333333/100000000000000000000000000000000:ℚ)

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

theorem constraints : ((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) :=
  ⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩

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
