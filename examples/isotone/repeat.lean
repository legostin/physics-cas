-- Certified interpolation of the fitted table and rational pair conditions.
-- Interval evaluation of the physical model and proposal search are external.
import PhysicsCAS.Isotone

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 48000000
set_option maxRecDepth 24000

def claim0 : Prop :=
  (1:ℚ)*(1+(0:ℚ)) ≤ (1:ℚ)*(1-(0:ℚ)) ∧
  (1:ℚ)*(1+(0:ℚ)) < (3:ℚ)*(1-(0:ℚ))

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def signedInput : Fin 2 → Fin 1 → ℚ :=
  ![![(9999999999/10000000000:ℚ)],
  ![(10000000001/10000000000:ℚ)]]

def fitted : Fin 2 → ℚ :=
  ![(9999999999/10000000000:ℚ),(29999999997/10000000000:ℚ)]

def claim1 : Prop :=
  ∃ f : (Fin 1 → ℝ) → ℝ, Monotone f ∧
    ∀ i, f (fun k => (signedInput i k:ℝ)) = (fitted i:ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  exact IsotoneFit.interpolate signedInput fitted (by decide +kernel)

def claim2 : Prop :=
  0 ≤ (1/10000000000:ℚ) ∧ (1/10000000000:ℚ) < 1 ∧
  0 < (1:ℚ) ∧ (1:ℚ) ≤ (1:ℚ) ∧
  signedInput 0 0 = (9999999999/10000000000:ℚ) ∧
  (1:ℚ)*(1-(1/10000000000:ℚ)) ≤ (9999999999/10000000000:ℚ) ∧
  (9999999999/10000000000:ℚ) ≤ (1:ℚ)*(1+(1/10000000000:ℚ)) ∧
  0 < (1:ℚ) ∧ (1:ℚ) ≤ (1:ℚ) ∧
  fitted 0 = (9999999999/10000000000:ℚ) ∧
  (1:ℚ)*(1-(1/10000000000:ℚ)) ≤ (9999999999/10000000000:ℚ) ∧
  (9999999999/10000000000:ℚ) ≤ (1:ℚ)*(1+(1/10000000000:ℚ)) ∧
  0 < (1:ℚ) ∧ (1:ℚ) ≤ (1:ℚ) ∧
  signedInput 1 0 = (10000000001/10000000000:ℚ) ∧
  (1:ℚ)*(1-(1/10000000000:ℚ)) ≤ (10000000001/10000000000:ℚ) ∧
  (10000000001/10000000000:ℚ) ≤ (1:ℚ)*(1+(1/10000000000:ℚ)) ∧
  0 < (3:ℚ) ∧ (3:ℚ) ≤ (3:ℚ) ∧
  fitted 1 = (29999999997/10000000000:ℚ) ∧
  (3:ℚ)*(1-(1/10000000000:ℚ)) ≤ (29999999997/10000000000:ℚ) ∧
  (29999999997/10000000000:ℚ) ≤ (3:ℚ)*(1+(1/10000000000:ℚ))

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

theorem constraints : (claim0 ∧ (claim1 ∧ claim2)) :=
  ⟨check0, ⟨check1, check2⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms IsotoneFit.extension
#print axioms IsotoneFit.ratio
#print axioms IsotoneFit.output
#print axioms IsotoneFit.chooseStrict
#print axioms IsotoneFit.chooseBoxes
#print axioms IsotoneFit.boxes
#print axioms IsotoneFit.sandwich
#print axioms IsotoneFit.before
#print axioms IsotoneFit.exclude
#print axioms IsotoneFit.excludeRelative
#print axioms IsotoneFit.interpolate
#print axioms Minimum.growth
#print axioms Minimum.interval
#print axioms Minimum.isolate
#print axioms Minimum.transverse
#print axioms GramFloor.sum_eq
#print axioms GramFloor.gram
#print axioms GramFloor.small
#print axioms GramFloor.floor
#print axioms GramFloor.integer
