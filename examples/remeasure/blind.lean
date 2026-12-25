-- Polynomial identities, observation bounds and common-source reconstructions.
-- Differentiation, kernel completeness, compilation and plan enumeration are external.
import PhysicsCAS.Orbit

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ x0 x1 x2 : ℝ, (((-1 : ℝ) * x2) * ((-1 : ℝ) * x0)) - (x2 * x0) = (0 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro x0 x1 x2
  ring

def claim1 : Prop :=
  ∀ x0 x1 x2 : ℝ, (((-1 : ℝ) * x0) * (((-1 : ℝ) * x2) + ((-1 : ℝ) * x0))) - (x0 * (x2 + x0)) = (0 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro x0 x1 x2
  ring

def claim2 : Prop :=
  ∀ x0 x1 x2 : ℝ, (((-1 : ℝ) * x0) * (((-1 : ℝ) * x2) + ((-1 : ℝ) * x1))) - (x0 * (x2 + x1)) = (0 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro x0 x1 x2
  ring

def claim3 : Prop :=
  ∀ x0 x1 x2 : ℝ, (((-1 : ℝ) * x2) * ((-1 : ℝ) * x1)) - (x2 * x1) = (0 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro x0 x1 x2
  ring

def claim4 : Prop :=
  (0 : ℝ) ≤ (0 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  ∀ x0 x1 x2 : ℝ, (x0 ^ 2) * (x2 * x1) + (x0 * x1) * ((-1 : ℝ) * x2 * x0) = 0

private theorem check7 : claim7 := by
  unfold claim7
  intro x0 x1 x2
  ring

theorem constraints : (((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ claim7))) :=
  ⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, check7⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms OrbitLaw.realize
#print axioms OrbitLaw.ray
#print axioms OrbitLaw.contrast
#print axioms OrbitLaw.rescale
#print axioms OrbitLaw.transfer
#print axioms OrbitLaw.material
#print axioms OrbitLaw.fractional
#print axioms OrbitLaw.span
#print axioms Calibrate.product
#print axioms Calibrate.lower
#print axioms Campaign.error
#print axioms OrbitLaw.observed
#print axioms OrbitLaw.secant
#print axioms OrbitLaw.band
#print axioms OrbitLaw.rectangle
#print axioms OrbitLaw.segment
#print axioms OrbitLaw.proxy
#print axioms OrbitLaw.overlap
