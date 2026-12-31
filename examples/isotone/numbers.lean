-- Certified interpolation of the fitted table and rational pair conditions.
-- Interval evaluation of the physical model and proposal search are external.
import PhysicsCAS.Isotone

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 48000000
set_option maxRecDepth 24000

def claim0 : Prop :=
  (2:ℚ)*(1+(1/5:ℚ)) ≤ (4:ℚ)*(1-(1/5:ℚ)) ∧
  (8:ℚ)*(1+(1/5:ℚ)) ≤ (12:ℚ)*(1-(1/5:ℚ)) ∧
  (4:ℚ)*(1+(1/5:ℚ)) < (14:ℚ)*(1-(1/5:ℚ))

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  (2:ℚ)*(1+(1/13:ℚ)) ≤ (3:ℚ)*(1-(1/13:ℚ)) ∧
  (6:ℚ)*(1+(1/13:ℚ)) ≤ (8:ℚ)*(1-(1/13:ℚ)) ∧
  (12:ℚ)*(1+(1/13:ℚ)) = (14:ℚ)*(1-(1/13:ℚ))

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  (1:ℚ)*(1+(1/13:ℚ)) ≤ (3:ℚ)*(1-(1/13:ℚ)) ∧
  (6:ℚ)*(1+(1/13:ℚ)) ≤ (7:ℚ)*(1-(1/13:ℚ)) ∧
  (1:ℚ)*(1+(1/13:ℚ)) < (12:ℚ)*(1-(1/13:ℚ))

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  (1:ℚ)*(1+(9/23:ℚ)) ≤ (11:ℚ)*(1-(9/23:ℚ)) ∧
  (7:ℚ)*(1+(9/23:ℚ)) ≤ (16:ℚ)*(1-(9/23:ℚ)) ∧
  (1:ℚ)*(1+(9/23:ℚ)) < (16:ℚ)*(1-(9/23:ℚ))

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def low : Fin 5 → Fin 3 → ℚ :=
  ![![(4:ℚ),(12:ℚ),(4:ℚ)],
  ![(1:ℚ),(7:ℚ),(1:ℚ)],
  ![(11:ℚ),(16:ℚ),(16:ℚ)],
  ![(3:ℚ),(6:ℚ),(12:ℚ)],
  ![(2:ℚ),(8:ℚ),(14:ℚ)]]

def high : Fin 5 → Fin 3 → ℚ :=
  ![![(4:ℚ),(12:ℚ),(4:ℚ)],
  ![(1:ℚ),(7:ℚ),(1:ℚ)],
  ![(11:ℚ),(16:ℚ),(16:ℚ)],
  ![(3:ℚ),(6:ℚ),(12:ℚ)],
  ![(2:ℚ),(8:ℚ),(14:ℚ)]]

def leftRow (s t : Bool) : Fin 5 :=
  if s then (if t then 4 else 4) else (if t then 3 else 2)

def rightRow (s t : Bool) : Fin 5 :=
  if s then (if t then 0 else 3) else (if t then 1 else 1)

def safe : ℚ := (9999999999/130000000000:ℚ)

def claim4 : Prop :=
  ∀ a v : Fin 5 → Fin 3 → ℝ,
    (∀ i k, (low i k:ℝ) ≤ a i k ∧ a i k ≤ (high i k:ℝ)) →
    (∀ i k, a i k*(1-safe) ≤ v i k ∧ v i k ≤ a i k*(1+safe)) →
    ¬ ∃ s t f, IsotoneFit.Law s t f ∧ ∀ i, f (v i 0) (v i 1) = v i 2

private theorem check4 : claim4 := by
  unfold claim4
  exact IsotoneFit.excludeRelative low high safe leftRow rightRow
    (by decide +kernel) (by decide +kernel)

def signedInput : Fin 5 → Fin 2 → ℚ :=
  ![![(48/13:ℚ),(-168/13:ℚ)],
  ![(12/13:ℚ),(-98/13:ℚ)],
  ![(154/13:ℚ),(-224/13:ℚ)],
  ![(36/13:ℚ),(-84/13:ℚ)],
  ![(24/13:ℚ),(-96/13:ℚ)]]

def fitted : Fin 5 → ℚ :=
  ![(48/13:ℚ),(12/13:ℚ),(192/13:ℚ),(168/13:ℚ),(168/13:ℚ)]

def claim5 : Prop :=
  ∃ f : (Fin 2 → ℝ) → ℝ, Monotone f ∧
    ∀ i, f (fun k => (signedInput i k:ℝ)) = (fitted i:ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  exact IsotoneFit.interpolate signedInput fitted (by decide +kernel)

def claim6 : Prop :=
  0 ≤ (1/13:ℚ) ∧ (1/13:ℚ) < 1 ∧
  0 < (4:ℚ) ∧ (4:ℚ) ≤ (4:ℚ) ∧
  signedInput 0 0 = (48/13:ℚ) ∧
  (4:ℚ)*(1-(1/13:ℚ)) ≤ (48/13:ℚ) ∧
  (48/13:ℚ) ≤ (4:ℚ)*(1+(1/13:ℚ)) ∧
  0 < (12:ℚ) ∧ (12:ℚ) ≤ (12:ℚ) ∧
  -signedInput 0 1 = (168/13:ℚ) ∧
  (12:ℚ)*(1-(1/13:ℚ)) ≤ (168/13:ℚ) ∧
  (168/13:ℚ) ≤ (12:ℚ)*(1+(1/13:ℚ)) ∧
  0 < (4:ℚ) ∧ (4:ℚ) ≤ (4:ℚ) ∧
  fitted 0 = (48/13:ℚ) ∧
  (4:ℚ)*(1-(1/13:ℚ)) ≤ (48/13:ℚ) ∧
  (48/13:ℚ) ≤ (4:ℚ)*(1+(1/13:ℚ)) ∧
  0 < (1:ℚ) ∧ (1:ℚ) ≤ (1:ℚ) ∧
  signedInput 1 0 = (12/13:ℚ) ∧
  (1:ℚ)*(1-(1/13:ℚ)) ≤ (12/13:ℚ) ∧
  (12/13:ℚ) ≤ (1:ℚ)*(1+(1/13:ℚ)) ∧
  0 < (7:ℚ) ∧ (7:ℚ) ≤ (7:ℚ) ∧
  -signedInput 1 1 = (98/13:ℚ) ∧
  (7:ℚ)*(1-(1/13:ℚ)) ≤ (98/13:ℚ) ∧
  (98/13:ℚ) ≤ (7:ℚ)*(1+(1/13:ℚ)) ∧
  0 < (1:ℚ) ∧ (1:ℚ) ≤ (1:ℚ) ∧
  fitted 1 = (12/13:ℚ) ∧
  (1:ℚ)*(1-(1/13:ℚ)) ≤ (12/13:ℚ) ∧
  (12/13:ℚ) ≤ (1:ℚ)*(1+(1/13:ℚ)) ∧
  0 < (11:ℚ) ∧ (11:ℚ) ≤ (11:ℚ) ∧
  signedInput 2 0 = (154/13:ℚ) ∧
  (11:ℚ)*(1-(1/13:ℚ)) ≤ (154/13:ℚ) ∧
  (154/13:ℚ) ≤ (11:ℚ)*(1+(1/13:ℚ)) ∧
  0 < (16:ℚ) ∧ (16:ℚ) ≤ (16:ℚ) ∧
  -signedInput 2 1 = (224/13:ℚ) ∧
  (16:ℚ)*(1-(1/13:ℚ)) ≤ (224/13:ℚ) ∧
  (224/13:ℚ) ≤ (16:ℚ)*(1+(1/13:ℚ)) ∧
  0 < (16:ℚ) ∧ (16:ℚ) ≤ (16:ℚ) ∧
  fitted 2 = (192/13:ℚ) ∧
  (16:ℚ)*(1-(1/13:ℚ)) ≤ (192/13:ℚ) ∧
  (192/13:ℚ) ≤ (16:ℚ)*(1+(1/13:ℚ)) ∧
  0 < (3:ℚ) ∧ (3:ℚ) ≤ (3:ℚ) ∧
  signedInput 3 0 = (36/13:ℚ) ∧
  (3:ℚ)*(1-(1/13:ℚ)) ≤ (36/13:ℚ) ∧
  (36/13:ℚ) ≤ (3:ℚ)*(1+(1/13:ℚ)) ∧
  0 < (6:ℚ) ∧ (6:ℚ) ≤ (6:ℚ) ∧
  -signedInput 3 1 = (84/13:ℚ) ∧
  (6:ℚ)*(1-(1/13:ℚ)) ≤ (84/13:ℚ) ∧
  (84/13:ℚ) ≤ (6:ℚ)*(1+(1/13:ℚ)) ∧
  0 < (12:ℚ) ∧ (12:ℚ) ≤ (12:ℚ) ∧
  fitted 3 = (168/13:ℚ) ∧
  (12:ℚ)*(1-(1/13:ℚ)) ≤ (168/13:ℚ)

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  0 < (2:ℚ) ∧ (2:ℚ) ≤ (2:ℚ) ∧
  signedInput 4 0 = (24/13:ℚ) ∧
  (2:ℚ)*(1-(1/13:ℚ)) ≤ (24/13:ℚ) ∧
  (24/13:ℚ) ≤ (2:ℚ)*(1+(1/13:ℚ)) ∧
  0 < (8:ℚ) ∧ (8:ℚ) ≤ (8:ℚ) ∧
  -signedInput 4 1 = (96/13:ℚ) ∧
  (8:ℚ)*(1-(1/13:ℚ)) ≤ (96/13:ℚ) ∧
  (96/13:ℚ) ≤ (8:ℚ)*(1+(1/13:ℚ)) ∧
  0 < (14:ℚ) ∧ (14:ℚ) ≤ (14:ℚ) ∧
  fitted 4 = (168/13:ℚ) ∧
  (14:ℚ)*(1-(1/13:ℚ)) ≤ (168/13:ℚ) ∧
  (168/13:ℚ) ≤ (14:ℚ)*(1+(1/13:ℚ))

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

theorem constraints : (((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ claim7))) :=
  ⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, check7⟩⟩⟩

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
