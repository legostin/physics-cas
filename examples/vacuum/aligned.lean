-- Exact interval arithmetic on supplied Taylor moments. Group selection,
-- compilation of the moments, and physical assumptions are external.
import PhysicsCAS.Vacuum

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

open VacuumLaw.Check
set_option maxRecDepth 12000

def claim0 : Prop :=
  1 < (5 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  Model.body ⟨4, 9, 1/1250, ⟨2/3, 3/4⟩, false, [⟨0, 4, 32, 32, 32⟩, ⟨2, 2, 192, 0, 192⟩, ⟨4, 0, 32, -32, 32⟩, ⟨0, 6, 192, 192, 192⟩, ⟨2, 4, 2880, 960, 2880⟩, ⟨4, 2, 2880, -960, 2880⟩, ⟨6, 0, 192, -192, 192⟩, ⟨0, 8, 1024, 1024, 1024⟩, ⟨2, 6, 28672, 14336, 28672⟩, ⟨4, 4, 71680, 0, 71680⟩, ⟨6, 2, 28672, -14336, 28672⟩, ⟨8, 0, 1024, -1024, 1024⟩]⟩
    0 0 0 ⟨33432006835937251168/270366668701171875, 24629892463478514995569/164062500000000000000⟩ ⟨-6942753245484246332/270366668701171875, -1196288668257726781477/54687500000000000000⟩ ⟨33432006835937251168/270366668701171875, 24629892463478514995569/164062500000000000000⟩ ⟨2347319085762355130917475373655664/160434865392744541168212890625, 14843791089057478570301177462535399007423/672912597656250000000000000000000000⟩ ⟨0, 117257096513923981743851/4429687500000000000000⟩ = true

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  0<(2347319085762355130917475373655664/160434865392744541168212890625:ℚ) ∧
  0<(33432006835937251168/270366668701171875:ℚ) ∧
  (1:ℚ) ≤ max 1 ((max ((I.mk 0 (1/1250)).pow 0 |>.mul ⟨33432006835937251168/270366668701171875, 24629892463478514995569/164062500000000000000⟩).abs.lo ((I.mk 0 (1/1250)).pow 0 |>.mul ⟨33432006835937251168/270366668701171875, 24629892463478514995569/164062500000000000000⟩).abs.lo)^2/((14843791089057478570301177462535399007423/672912597656250000000000000000000000)*(1/1250)^0)) ∧
  (0:ℚ) ≤ 117257096513923981743851/4429687500000000000000 ∧
  (117257096513923981743851/4429687500000000000000:ℚ)^2 < (4*((5277781842005815520173034667968750000000000000000000000000000/329000187783351667330172772559435347720016867125704268083601:ℚ)^2-1))*(2347319085762355130917475373655664/160434865392744541168212890625)*(0:ℚ)^0

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

theorem constraints : (claim0 ∧ (claim1 ∧ claim2)) :=
  ⟨check0, ⟨check1, check2⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms VacuumLaw.exponential
#print axioms VacuumLaw.argumentRate
#print axioms VacuumLaw.second
#print axioms VacuumLaw.collect
#print axioms VacuumLaw.collapse
#print axioms VacuumLaw.det
#print axioms VacuumLaw.upper
#print axioms VacuumLaw.right
#print axioms VacuumLaw.sign
#print axioms VacuumLaw.saddle
#print axioms VacuumLaw.hierarchy
#print axioms VacuumLaw.massRatio
#print axioms VacuumLaw.screen
#print axioms VacuumLaw.reflection
#print axioms VacuumLaw.scaled
#print axioms VacuumLaw.derivative
#print axioms VacuumLaw.reflected
#print axioms VacuumLaw.angles
#print axioms VacuumLaw.octagon
#print axioms VacuumLaw.tail
#print axioms VacuumLaw.nonnegative
#print axioms VacuumLaw.twist
