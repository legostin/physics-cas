-- Cross products, compiled conflicts and sign-complete fractional exclusions.
-- Model compilation, interval extension, locus search and planning are external.
import PhysicsCAS.Response

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 : ℝ, ((-1 : ℝ) * z1^1 + (129/16 : ℝ))*((-4 : ℝ) * z1^1 + (237/4 : ℝ))-((4 : ℝ))*((1 : ℝ) * z1^2 + (-177/8 : ℝ) * z1^1 + (27729/256 : ℝ)) = ((-3 : ℝ) * z1^1 + (711/16 : ℝ))

private theorem check0 : claim0 := by
  unfold claim0
  intros
  ring

def claim1 : Prop :=
  (0 : ℝ) < |(3 : ℝ)|

private theorem check1 : claim1 := by
  unfold claim1
  norm_num [abs_of_neg]

def claim2 : Prop :=
  (0 : ℝ) < |(-44875/2048 : ℝ)|

private theorem check2 : claim2 := by
  unfold claim2
  norm_num [abs_of_neg]

theorem constraints : (claim0 ∧ (claim1 ∧ claim2)) :=
  ⟨check0, ⟨check1, check2⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Response.window
#print axioms Response.equal
#print axioms Response.product
#print axioms Response.cone
#print axioms Response.detune
#print axioms Response.slope
