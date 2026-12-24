-- Compiled kinematic identities. Enumeration and tensor reduction are external.
import PhysicsCAS.Amplitude

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z4 z5 z10 : ℝ, (1 : ℝ) * z4 = (0 : ℝ) →
    (1 : ℝ) * z5 = (1 : ℝ) →
    (1 : ℝ) * z10 = (0 : ℝ) →
    (-2 : ℝ) * z4 + (-2 : ℝ) * z5 + (1 : ℝ) * z10 = (0 : ℝ) →
    (0 : ℝ) = 1

private theorem check0 : claim0 := by
  unfold claim0
  intro z4 z5 z10 h0 h1 h2 h3
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h1 + (-1/2 : ℝ) * h2 + (1/2 : ℝ) * h3

def claim1 : Prop :=
  ∀ s u a b c d w z : ℝ, (s*(a + s*z) + s*(b + z*(-s - u)) + u*(a + s*z)) = (a*s + a*u + b*s) ∧ (a*s + a*u + b*s) = (a*s + a*u + b*s)

private theorem check1 : claim1 := by
  unfold claim1
  intros; constructor <;> ring

def claim2 : Prop :=
  ∀ s u a b c d w z : ℝ, (-d*(b + z*(-s - u)) - s*(d*z + w) - u*(d*z + w)) = (-b*d - s*w - u*w) ∧ (-b*(d + z*(-s - u)) - s*(b*z + w) - u*(b*z + w)) = (-b*d - s*w - u*w)

private theorem check2 : claim2 := by
  unfold claim2
  intros; constructor <;> ring

def claim3 : Prop :=
  ∀ s u a b c d w z : ℝ, (c*s*(a + s*z) + c*s*(b + z*(-s - u)) + c*u*(a + s*z) + d*u*(a + s*z) - s*u*(d*z + w)) = (a*c*s + a*c*u + a*d*u + b*c*s - s*u*w) ∧ (a*s*(c + u*z) + a*u*(c + u*z) + a*u*(d + z*(-s - u)) + b*s*(c + u*z) - s*u*(b*z + w)) = (a*c*s + a*c*u + a*d*u + b*c*s - s*u*w)

private theorem check3 : claim3 := by
  unfold claim3
  intros; constructor <;> ring

def claim4 : Prop :=
  ∀ s u a b c d w : ℝ, (-(a*c*u + a*d*u)^2) = (-a^2*u^2*(c + d)^2)

private theorem check4 : claim4 := by
  unfold claim4
  intros; ring

def claim5 : Prop :=
  ∀ s u a b c d w : ℝ, (-(a*c*s + b*c*s)^2) = (-c^2*s^2*(a + b)^2)

private theorem check5 : claim5 := by
  unfold claim5
  intros; ring

def claim6 : Prop :=
  ∀ s u a b c d w : ℝ, (-(a*c*s + a*c*u + a*d*u + b*c*s - s*u*w)^2) = (-(a*c*s + a*c*u + a*d*u + b*c*s - s*u*w)^2)

private theorem check6 : claim6 := by
  unfold claim6
  intros; ring

def claim7 : Prop :=
  ∀ s u P F K : ℝ, (0) = 0 ∧ (0) = 0

private theorem check7 : claim7 := by
  unfold claim7
  intros; constructor <;> ring

theorem constraints : (((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ claim7))) :=
  ⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, check7⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Amplitude.product
#print axioms Amplitude.distinguish
#print axioms Amplitude.recover
#print axioms Amplitude.discriminant
#print axioms Amplitude.simpleZero
#print axioms Amplitude.noPair
#print axioms Amplitude.removeFF
#print axioms Amplitude.invisible
#print axioms Amplitude.contrast
