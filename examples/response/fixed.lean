-- Cross products, compiled conflicts and sign-complete fractional exclusions.
-- Model compilation, interval extension, locus search and planning are external.
import PhysicsCAS.Response

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 : ℝ, ((1 : ℝ) * z0^1 + (-1 : ℝ) * z1^1 + (1/32 : ℝ))*((1 : ℝ) * z0^2 + (-2 : ℝ) * z0^1 * z1^1 + (-1/32 : ℝ) * z0^1 + (1 : ℝ) * z1^2 + (-1/32 : ℝ) * z1^1)-((1 : ℝ) * z0^1 + (-1 : ℝ) * z1^1 + (1/32 : ℝ))*((1 : ℝ) * z0^2 + (-2 : ℝ) * z0^1 * z1^1 + (1/32 : ℝ) * z0^1 + (1 : ℝ) * z1^2 + (-3/32 : ℝ) * z1^1) = ((-1/16 : ℝ) * z0^2 + (1/8 : ℝ) * z0^1 * z1^1 + (-1/512 : ℝ) * z0^1 + (-1/16 : ℝ) * z1^2 + (1/512 : ℝ) * z1^1)

private theorem check0 : claim0 := by
  unfold claim0
  intros
  ring

def claim1 : Prop :=
  ∀ z0 : ℝ, ((1 : ℝ))*((-1 : ℝ) * z0^1)*((32 : ℝ))*((16 : ℝ)) = ((1 : ℝ))*((-1 : ℝ) * z0^1)*((32 : ℝ))*((16 : ℝ))

private theorem check1 : claim1 := by
  unfold claim1
  intro z0
  ring

def claim2 : Prop :=
  ∀ z0 : ℝ, ((0 : ℝ))*((-64 : ℝ) * z0^1)*((1 : ℝ))*((1024 : ℝ)) = ((0 : ℝ))*((-64 : ℝ) * z0^1 + (-2 : ℝ))*((1 : ℝ))*((1024 : ℝ))

private theorem check2 : claim2 := by
  unfold claim2
  intro z0
  ring

def claim3 : Prop :=
  (0 : ℝ) < |(1/16 : ℝ)|

private theorem check3 : claim3 := by
  unfold claim3
  norm_num [abs_of_neg]

theorem constraints : ((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) :=
  ⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Response.window
#print axioms Response.equal
#print axioms Response.product
#print axioms Response.cone
#print axioms Response.detune
#print axioms Response.slope
