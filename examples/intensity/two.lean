-- Polynomial equalities after kinematic reduction. Grid conversion and search are external.
import PhysicsCAS.Intensity

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ t z : ℝ, ((-t^7*z + 4*t^6*z^2 - 4*t^5*z^3 + t^2 - 4*t*z + 4*z^2)^2 + (t^7*z - 8*t^6*z^2 + 24*t^5*z^3 - 32*t^4*z^4 + 16*t^3*z^5 + t^2)^2) = ((t^7*z - 4*t^6*z^2 + 4*t^5*z^3 + t^2 - 4*t*z + 4*z^2)^2 + (-t^7*z + 8*t^6*z^2 - 24*t^5*z^3 + 32*t^4*z^4 - 16*t^3*z^5 + t^2)^2)

private theorem check0 : claim0 := by
  unfold claim0
  intros; ring

def claim1 : Prop :=
  ∀ t z : ℝ, ((-4*t^7*z + 8*t^6*z^2 - 4*t^5*z^3 + 4*t^2 - 8*t*z + 4*z^2)^2 + (4*t^7*z - 16*t^6*z^2 + 24*t^5*z^3 - 16*t^4*z^4 + 4*t^3*z^5 + 4*t^2)^2) = ((4*t^7*z - 8*t^6*z^2 + 4*t^5*z^3 + 4*t^2 - 8*t*z + 4*z^2)^2 + (-4*t^7*z + 16*t^6*z^2 - 24*t^5*z^3 + 16*t^4*z^4 - 4*t^3*z^5 + 4*t^2)^2)

private theorem check1 : claim1 := by
  unfold claim1
  intros; ring

def claim2 : Prop :=
  let t := (-1/5 : ℝ)
  let z := (-4/5 : ℝ)
  ((-9*t^7*z + 12*t^6*z^2 - 4*t^5*z^3 + 9*t^2 - 12*t*z + 4*z^2)^2 + (5*t^7*z - 24*t^6*z^2 + 24*t^5*z^3 - 8*t^3*z^5 + 9*t^2)^2) ≠ ((9*t^7*z - 12*t^6*z^2 + 4*t^5*z^3 + 9*t^2 - 12*t*z + 4*z^2)^2 + (-5*t^7*z + 24*t^6*z^2 - 24*t^5*z^3 + 8*t^3*z^5 + 9*t^2)^2)

private theorem check2 : claim2 := by
  unfold claim2
  dsimp only
  norm_num

theorem constraints : (claim0 ∧ (claim1 ∧ claim2)) :=
  ⟨check0, ⟨check1, check2⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Intensity.midpoint
#print axioms Intensity.contrast
#print axioms Intensity.unique
