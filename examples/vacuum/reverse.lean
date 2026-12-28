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
  2 ≤ (5 : ℝ)^2

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  Model.body ⟨4, 9, 1/1250, ⟨2/3, 3/4⟩, false, [⟨1, 3, 128, 64, 32⟩, ⟨2, 2, 0, 0, 192⟩, ⟨3, 1, 128, -64, 32⟩, ⟨1, 5, 1152, 768, 672⟩, ⟨2, 4, 0, 0, 1920⟩, ⟨3, 3, 3840, 0, 960⟩, ⟨4, 2, 0, 0, 1920⟩, ⟨5, 1, 1152, -768, 672⟩, ⟨0, 8, 128, 128, 128⟩, ⟨1, 7, 7168, 5376, 5376⟩, ⟨2, 6, 3584, 1792, 14336⟩, ⟨3, 5, 50176, 12544, 23296⟩, ⟨4, 4, 8960, 0, 44800⟩, ⟨5, 3, 50176, -12544, 23296⟩, ⟨6, 2, 3584, -1792, 14336⟩, ⟨7, 1, 7168, -5376, 5376⟩, ⟨8, 0, 128, -128, 128⟩]⟩
    0 0 0 ⟨-2050782054234518942287/13671875000000000000, -1455999999999972914858407/11812500000000000000000⟩ ⟨2570311862124655790681/164062500000000000000, 343000145152038680201593/11812500000000000000000⟩ ⟨7847652510358419770681/164062500000000000000, 911750425250082673821593/11812500000000000000000⟩ ⟨-247593931121708013703169722125429656429190299239/19933593750000000000000000000000000000000000, -242894903592230901052544232992231048064263591/39550781250000000000000000000000000000000⟩ ⟨2021030980745779138347439/11812500000000000000000, 2683626120108707039957561/11812500000000000000000⟩ = true

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  (-242894903592230901052544232992231048064263591/39550781250000000000000000000000000000000:ℚ)<0

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

theorem constraints : ((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) :=
  ⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩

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
