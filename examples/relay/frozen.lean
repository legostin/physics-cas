-- Active lower bounds on the common level problem. For a two-signal obstruction,
-- also check the constant witness and the lower bound for all nonnegative gains.
-- Inputs, interval enclosures, LP construction and the physical law remain external.
import PhysicsCAS.Relay

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (34255260000000/102933557094169 : ℝ)^2 + (97066442905831/102933557094169 : ℝ)^2 = 1

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  (30891220000000/102385668682721 : ℝ)^2 + (97614331317279/102385668682721 : ℝ)^2 = 1

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

theorem constraints : (claim0 ∧ claim1) :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms RelayLaw.necessary
#print axioms RelayLaw.sufficient
#print axioms RelayLaw.every
#print axioms RelayLaw.pairs
#print axioms RelayLaw.inverse
#print axioms RelayLaw.lower
#print axioms RelayLaw.adverse
#print axioms RelayLaw.cone
#print axioms RelayLaw.mix
#print axioms RelayLaw.retain
