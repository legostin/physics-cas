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
  (-1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  (0 : ℝ) ≤ (0 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (-1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (1 : ℝ) * z3 ≤ (1 : ℝ) →
  (1 : ℝ) * z3 ≤ (1 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  intro z0 z1 z2 z3 h0
  linear_combination (1 : ℝ) * h0

def claim10 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z0 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 ≤ (0 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  intro z0 z1 z2 h0
  linear_combination (1 : ℝ) * h0

def claim11 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1 : ℝ) * z0 ≤ (0 : ℝ) →
  (1 : ℝ) * z0 ≤ (0 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  intro z0 z1 z2 h0
  linear_combination (1 : ℝ) * h0

def claim12 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (0 : ℝ) ≤ (-1 : ℝ) →
  (0 : ℝ) ≤ (-1 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  intro z0 z1 z2 z3 h0
  linear_combination (1 : ℝ) * h0

def claim13 : Prop :=
  (-1 : ℝ) < 0

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  (1 : ℝ) * (1 : ℝ) + (-1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z0 ≤ (-1 : ℝ) →
  (-1 : ℝ) * z0 ≤ (-1 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  intro z0 z1 z2 h0
  linear_combination (1 : ℝ) * h0

def claim16 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1 : ℝ) * z0 ≤ (1 : ℝ) →
  (1 : ℝ) * z0 ≤ (1 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  intro z0 z1 z2 h0
  linear_combination (1 : ℝ) * h0

def claim17 : Prop :=
  (2 : ℝ) ≤ ((2 : ℝ) / (1 : ℝ)) ∧ ((2 : ℝ) / (1 : ℝ)) ≤ (2 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  (1 : ℝ) * (1 : ℝ) + (-1 : ℝ) * (2 : ℝ) + (1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  (-1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (2 : ℝ) + (-1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1 : ℝ) * z0 + (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 ≤ (-1 : ℝ) →
  (1 : ℝ) * z0 + (-1 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (1 : ℝ) * z0 + (-1 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (-2 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  intro z0 z1 z2 h0 h1 h2
  linear_combination (2 : ℝ) * h0 + (2 : ℝ) * h1 + (1 : ℝ) * h2

def claim21 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z0 + (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (1 : ℝ) * z0 ≤ (1 : ℝ) →
  (-1 : ℝ) * z0 + (1 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (1 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (2 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  intro z0 z1 z2 h0 h1 h2
  linear_combination (2 : ℝ) * h0 + (2 : ℝ) * h1 + (1 : ℝ) * h2

def claim22 : Prop :=
  (1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (2 : ℝ) + (-1 : ℝ) * (1 : ℝ) ≤ (2 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  (-1 : ℝ) * (1 : ℝ) + (-1 : ℝ) * (2 : ℝ) + (1 : ℝ) * (1 : ℝ) ≤ (-2 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  0 < (1 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  (0 : ℝ) + ((0 : ℝ)) = (1 : ℝ) * (0 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  (0 : ℝ) + ((1 : ℝ) * (1 : ℝ)) = (1 : ℝ) * (1 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

def claim27 : Prop :=
  (0 : ℝ) + ((1 : ℝ) * (2 : ℝ)) = (1 : ℝ) * (2 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  norm_num

def claim28 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) * (0 : ℝ) ∧ (1 : ℝ) * (0 : ℝ) ≤ (0 : ℝ) * (1 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) * (1 : ℝ) ∧ (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) * (1 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  norm_num

def claim30 : Prop :=
  (2 : ℝ) * (1 : ℝ) ≤ (1 : ℝ) * (2 : ℝ) ∧ (1 : ℝ) * (2 : ℝ) ≤ (2 : ℝ) * (1 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  ∀ x0 x1 x2 : ℝ, (x0 ^ 2) * (x2 * x1) + (x0 * x1) * ((-1 : ℝ) * x2 * x0) = 0

private theorem check31 : claim31 := by
  unfold claim31
  intro x0 x1 x2
  ring

theorem constraints : (((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ claim7))) ∧ (((claim8 ∧ claim9) ∧ (claim10 ∧ claim11)) ∧ ((claim12 ∧ claim13) ∧ (claim14 ∧ claim15)))) ∧ ((((claim16 ∧ claim17) ∧ (claim18 ∧ claim19)) ∧ ((claim20 ∧ claim21) ∧ (claim22 ∧ claim23))) ∧ (((claim24 ∧ claim25) ∧ (claim26 ∧ claim27)) ∧ ((claim28 ∧ claim29) ∧ (claim30 ∧ claim31))))) :=
  ⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, check7⟩⟩⟩, ⟨⟨⟨check8, check9⟩, ⟨check10, check11⟩⟩, ⟨⟨check12, check13⟩, ⟨check14, check15⟩⟩⟩⟩, ⟨⟨⟨⟨check16, check17⟩, ⟨check18, check19⟩⟩, ⟨⟨check20, check21⟩, ⟨check22, check23⟩⟩⟩, ⟨⟨⟨check24, check25⟩, ⟨check26, check27⟩⟩, ⟨⟨check28, check29⟩, ⟨check30, check31⟩⟩⟩⟩⟩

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
