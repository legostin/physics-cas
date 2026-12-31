-- Arithmetic of scale tests and local bounds. Model translation, enumeration and enclosures are external.
import PhysicsCAS.Dilation

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

def claim0 : Prop :=
  (1:ℚ)*(1:ℚ) = (1:ℚ)

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  (1:ℚ) < (2:ℚ) ∧
  (1:ℚ)*(2:ℚ) = (2:ℚ)

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  ((1:ℚ)-(1:ℚ))*((1:ℚ)-(2:ℚ)) = (0:ℚ) ∧
  ((1:ℚ) = (1:ℚ) ∨ (1:ℚ) = (2:ℚ))

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  (2:ℚ)*(1:ℚ) = (2:ℚ) ∧
  ((2:ℚ)-(1:ℚ))*((2:ℚ)-(2:ℚ)) = (0:ℚ) ∧
  ((2:ℚ) = (1:ℚ) ∨ (2:ℚ) = (2:ℚ))

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  (3:ℚ)*(1:ℚ) = (3:ℚ) ∧
  ((3:ℚ)-(1:ℚ))*((3:ℚ)-(2:ℚ)) = (2:ℚ)

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  (4:ℚ)*(1:ℚ) = (4:ℚ) ∧
  ((4:ℚ)-(1:ℚ))*((4:ℚ)-(2:ℚ)) = (6:ℚ)

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  (3/2:ℚ)*(1:ℚ) = (3/2:ℚ) ∧
  ((3/2:ℚ)-(1:ℚ))*((3/2:ℚ)-(2:ℚ)) = (-1/4:ℚ)

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  (-1:ℚ)*(1:ℚ) = (-1:ℚ) ∧
  ((-1:ℚ)-(1:ℚ))*((-1:ℚ)-(2:ℚ)) = (6:ℚ)

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  ∀ B C A K : ℝ, IsLocalMin (PowerTest.profile (1 : ℝ) (2 : ℝ) (3 : ℝ) (4 : ℝ) B C A K (PowerTest.power 0 0)) 0 →
    0 ≤ B+C-A+K → (1/3 : ℝ)*A ≤ K

private theorem check8 : claim8 := by
  unfold claim8
  intro B C A K hm he
  apply Dilation.floorRatio hm he <;> norm_num [PowerTest.residue]

theorem constraints : (((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ (claim7 ∧ claim8)))) :=
  ⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, ⟨check7, check8⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms PowerTest.necessary
#print axioms PowerTest.diff
#print axioms PowerTest.first
#print axioms PowerTest.eliminate
#print axioms PowerTest.extra
#print axioms GaugeCeiling.poly
#print axioms GaugeCeiling.slope
#print axioms GaugeCeiling.paid
#print axioms GaugeCeiling.below
#print axioms GaugeCeiling.balance
#print axioms GaugeCeiling.compactify
#print axioms GaugeCeiling.cancellation
#print axioms GaugeCeiling.ceiling
#print axioms GaugeCeiling.atMinimum
#print axioms GaugeCeiling.large
#print axioms GaugeCeiling.twenty
#print axioms ScaleOrbit.recover
#print axioms ScaleOrbit.volume
#print axioms ScaleOrbit.transform
#print axioms ScaleOrbit.restriction
#print axioms ScaleOrbit.radial
#print axioms ScaleOrbit.fourPowers
#print axioms ScaleStability.linear
#print axioms ScaleStability.quadratic
#print axioms ScaleStability.strict
#print axioms ScaleStability.sharp
#print axioms Dilation.domain
#print axioms Dilation.base
#print axioms Dilation.other
#print axioms Dilation.radialSlope
#print axioms Dilation.balances
#print axioms Dilation.critical
#print axioms Dilation.pullback
#print axioms Dilation.stationary
#print axioms Dilation.test
#print axioms Dilation.stability
#print axioms Dilation.stable
#print axioms Dilation.strip
#print axioms Dilation.sensitivity
#print axioms Dilation.winding
#print axioms Dilation.floorRatio
#print axioms Minimum.growth
#print axioms Minimum.interval
#print axioms Minimum.isolate
#print axioms Minimum.transverse
#print axioms GramFloor.sum_eq
#print axioms GramFloor.gram
#print axioms GramFloor.small
#print axioms GramFloor.floor
#print axioms GramFloor.integer
