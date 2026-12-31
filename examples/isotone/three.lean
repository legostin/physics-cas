-- Certified interpolation of the fitted table and rational pair conditions.
-- Interval evaluation of the physical model and proposal search are external.
import PhysicsCAS.Isotone

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 48000000
set_option maxRecDepth 24000

def claim0 : Prop :=
  (1:ℚ)*(1+(1/3:ℚ)) ≤ (2:ℚ)*(1-(1/3:ℚ)) ∧
  (1:ℚ)*(1+(1/3:ℚ)) ≤ (2:ℚ)*(1-(1/3:ℚ)) ∧
  (1:ℚ)*(1+(1/3:ℚ)) ≤ (2:ℚ)*(1-(1/3:ℚ)) ∧
  (1:ℚ)*(1+(1/3:ℚ)) < (4:ℚ)*(1-(1/3:ℚ))

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  (1:ℚ)*(1+(1/5:ℚ)) ≤ (7/2:ℚ)*(1-(1/5:ℚ)) ∧
  (1:ℚ)*(1+(1/5:ℚ)) ≤ (4:ℚ)*(1-(1/5:ℚ)) ∧
  (2:ℚ)*(1+(1/5:ℚ)) ≤ (3:ℚ)*(1-(1/5:ℚ)) ∧
  (1:ℚ)*(1+(1/5:ℚ)) < (9/2:ℚ)*(1-(1/5:ℚ))

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def signedInput : Fin 3 → Fin 3 → ℚ :=
  ![![(4/5:ℚ),(4/5:ℚ),(8/5:ℚ)],
  ![(8/5:ℚ),(12/5:ℚ),(4/5:ℚ)],
  ![(14/5:ℚ),(16/5:ℚ),(12/5:ℚ)]]

def fitted : Fin 3 → ℚ :=
  ![(4/5:ℚ),(16/5:ℚ),(18/5:ℚ)]

def claim2 : Prop :=
  ∃ f : (Fin 3 → ℝ) → ℝ, Monotone f ∧
    ∀ i, f (fun k => (signedInput i k:ℝ)) = (fitted i:ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  exact IsotoneFit.interpolate signedInput fitted (by decide +kernel)

def claim3 : Prop :=
  0 ≤ (1/5:ℚ) ∧ (1/5:ℚ) < 1 ∧
  0 < (1:ℚ) ∧ (1:ℚ) ≤ (1:ℚ) ∧
  signedInput 0 0 = (4/5:ℚ) ∧
  (1:ℚ)*(1-(1/5:ℚ)) ≤ (4/5:ℚ) ∧
  (4/5:ℚ) ≤ (1:ℚ)*(1+(1/5:ℚ)) ∧
  0 < (1:ℚ) ∧ (1:ℚ) ≤ (1:ℚ) ∧
  signedInput 0 1 = (4/5:ℚ) ∧
  (1:ℚ)*(1-(1/5:ℚ)) ≤ (4/5:ℚ) ∧
  (4/5:ℚ) ≤ (1:ℚ)*(1+(1/5:ℚ)) ∧
  0 < (2:ℚ) ∧ (2:ℚ) ≤ (2:ℚ) ∧
  signedInput 0 2 = (8/5:ℚ) ∧
  (2:ℚ)*(1-(1/5:ℚ)) ≤ (8/5:ℚ) ∧
  (8/5:ℚ) ≤ (2:ℚ)*(1+(1/5:ℚ)) ∧
  0 < (1:ℚ) ∧ (1:ℚ) ≤ (1:ℚ) ∧
  fitted 0 = (4/5:ℚ) ∧
  (1:ℚ)*(1-(1/5:ℚ)) ≤ (4/5:ℚ) ∧
  (4/5:ℚ) ≤ (1:ℚ)*(1+(1/5:ℚ)) ∧
  0 < (2:ℚ) ∧ (2:ℚ) ≤ (2:ℚ) ∧
  signedInput 1 0 = (8/5:ℚ) ∧
  (2:ℚ)*(1-(1/5:ℚ)) ≤ (8/5:ℚ) ∧
  (8/5:ℚ) ≤ (2:ℚ)*(1+(1/5:ℚ)) ∧
  0 < (2:ℚ) ∧ (2:ℚ) ≤ (3:ℚ) ∧
  signedInput 1 1 = (12/5:ℚ) ∧
  (3:ℚ)*(1-(1/5:ℚ)) ≤ (12/5:ℚ) ∧
  (12/5:ℚ) ≤ (2:ℚ)*(1+(1/5:ℚ)) ∧
  0 < (1:ℚ) ∧ (1:ℚ) ≤ (1:ℚ) ∧
  signedInput 1 2 = (4/5:ℚ) ∧
  (1:ℚ)*(1-(1/5:ℚ)) ≤ (4/5:ℚ) ∧
  (4/5:ℚ) ≤ (1:ℚ)*(1+(1/5:ℚ)) ∧
  0 < (4:ℚ) ∧ (4:ℚ) ≤ (4:ℚ) ∧
  fitted 1 = (16/5:ℚ) ∧
  (4:ℚ)*(1-(1/5:ℚ)) ≤ (16/5:ℚ) ∧
  (16/5:ℚ) ≤ (4:ℚ)*(1+(1/5:ℚ)) ∧
  0 < (7/2:ℚ) ∧ (7/2:ℚ) ≤ (7/2:ℚ) ∧
  signedInput 2 0 = (14/5:ℚ) ∧
  (7/2:ℚ)*(1-(1/5:ℚ)) ≤ (14/5:ℚ) ∧
  (14/5:ℚ) ≤ (7/2:ℚ)*(1+(1/5:ℚ)) ∧
  0 < (4:ℚ) ∧ (4:ℚ) ≤ (4:ℚ) ∧
  signedInput 2 1 = (16/5:ℚ) ∧
  (4:ℚ)*(1-(1/5:ℚ)) ≤ (16/5:ℚ) ∧
  (16/5:ℚ) ≤ (4:ℚ)*(1+(1/5:ℚ)) ∧
  0 < (3:ℚ) ∧ (3:ℚ) ≤ (3:ℚ) ∧
  signedInput 2 2 = (12/5:ℚ) ∧
  (3:ℚ)*(1-(1/5:ℚ)) ≤ (12/5:ℚ) ∧
  (12/5:ℚ) ≤ (3:ℚ)*(1+(1/5:ℚ)) ∧
  0 < (9/2:ℚ) ∧ (9/2:ℚ) ≤ (9/2:ℚ) ∧
  fitted 2 = (18/5:ℚ) ∧
  (9/2:ℚ)*(1-(1/5:ℚ)) ≤ (18/5:ℚ)

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  (18/5:ℚ) ≤ (9/2:ℚ)*(1+(1/5:ℚ))

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

theorem constraints : ((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) :=
  ⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩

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
