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
  Model.body ⟨4, 9, 1/5000, ⟨2/3, 3/4⟩, true, [⟨2, 2, 192, 0, 0⟩, ⟨0, 5, 50, 50, 50⟩, ⟨2, 3, 20, 100, 500⟩, ⟨4, 1, 90, -150, 250⟩, ⟨2, 4, 1920, 0, 0⟩, ⟨4, 2, 1920, 0, 0⟩, ⟨0, 7, 350, 350, 350⟩, ⟨2, 5, 2310, 3150, 7350⟩, ⟨4, 3, 2170, -1750, 12250⟩, ⟨6, 1, 1442, -1750, 2450⟩, ⟨2, 6, 13440, 0, 0⟩, ⟨4, 4, 44800, 0, 0⟩, ⟨6, 2, 13440, 0, 0⟩]⟩
    0 1 1 ⟨597308209895141961286669/7000000000000000000000, 756000015750000167138331/7000000000000000000000⟩ ⟨-2262695372178397927/147656250000000000, -118398435423527361271/12600000000000000000⟩ ⟨-344695319537138014993/4200000000000000000, -27824401855466806/432586669921875⟩ ⟨-63323624611343925337290016891187436990827547313/7144200000000000000000000000000000000000000, -8309871831845972199670721374375689904607/1514053344726562500000000000000000000⟩ ⟨597308209895141961286669/7000000000000000000000, 1134172371284768819714993/10500000000000000000000⟩ = true

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  (-8309871831845972199670721374375689904607/1514053344726562500000000000000000000:ℚ)<0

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
