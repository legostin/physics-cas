-- Polynomial equalities after kinematic reduction. Grid conversion and search are external.
import PhysicsCAS.Intensity

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ t z : ℝ, ((-t^7*z + 4*t^6*z^2 - 4*t^5*z^3 + t^2 - 4*t*z + 4*z^2)^2 + (t^7*z - 8*t^6*z^2 + 24*t^5*z^3 - 32*t^4*z^4 + 16*t^3*z^5 + t^2)^2) = (2*t^14*z^2 - 24*t^13*z^3 + 136*t^12*z^4 - 480*t^11*z^5 + 1136*t^10*z^6 - 1792*t^9*z^7 + 1792*t^8*z^8 - 1024*t^7*z^9 + 256*t^6*z^10 + 2*t^4 - 8*t^3*z + 24*t^2*z^2 - 32*t*z^3 + 16*z^4)

private theorem check0 : claim0 := by
  unfold claim0
  intros; ring

def claim1 : Prop :=
  ∀ t z : ℝ, ((-4*t^7*z + 8*t^6*z^2 - 4*t^5*z^3 + 4*t^2 - 8*t*z + 4*z^2)^2 + (4*t^7*z - 16*t^6*z^2 + 24*t^5*z^3 - 16*t^4*z^4 + 4*t^3*z^5 + 4*t^2)^2) = (32*t^14*z^2 - 192*t^13*z^3 + 544*t^12*z^4 - 960*t^11*z^5 + 1136*t^10*z^6 - 896*t^9*z^7 + 448*t^8*z^8 - 128*t^7*z^9 + 16*t^6*z^10 + 32*t^4 - 64*t^3*z + 96*t^2*z^2 - 64*t*z^3 + 16*z^4)

private theorem check1 : claim1 := by
  unfold claim1
  intros; ring

def claim2 : Prop :=
  ∀ t z : ℝ, ((-9*t^7*z + 12*t^6*z^2 - 4*t^5*z^3 + 9*t^2 - 12*t*z + 4*z^2)^2 + (5*t^7*z - 24*t^6*z^2 + 24*t^5*z^3 - 8*t^3*z^5 + 9*t^2)^2) = (106*t^14*z^2 - 456*t^13*z^3 + 1032*t^12*z^4 - 1248*t^11*z^5 + 512*t^10*z^6 + 384*t^9*z^7 - 72*t^9*z - 384*t^8*z^8 + 64*t^6*z^10 + 192*t^6*z^4 - 176*t^5*z^5 + 162*t^4 - 216*t^3*z + 216*t^2*z^2 - 96*t*z^3 + 16*z^4)

private theorem check2 : claim2 := by
  unfold claim2
  intros; ring

theorem constraints : (claim0 ∧ (claim1 ∧ claim2)) :=
  ⟨check0, ⟨check1, check2⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Intensity.midpoint
#print axioms Intensity.contrast
#print axioms Intensity.unique
