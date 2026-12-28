-- Kernel checks the compiled trees and amplitude cuts.
-- Row coefficients, observation windows and physical input are external.
import PhysicsCAS.Phase

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

def claim0 : Prop :=
  (-21:ℚ) < (2:ℚ) ∧
  0 ≤ (0:ℚ)

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  0 < (4999/5000:ℚ) ∧
  (-21:ℚ)*(4999/5000:ℚ) ≤ (-21:ℚ)*(4999/5000:ℚ) ∧
  (-21:ℚ)*(5001/5000:ℚ) ≤ (-21:ℚ)*(4999/5000:ℚ) ∧
  0 < (14979/5000:ℚ) ∧
  (14979/5000:ℚ) ≤ (3:ℚ)-(1:ℚ)-(0:ℚ)-2*(10:ℚ)-(-21:ℚ)*(4999/5000:ℚ)

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

theorem constraints : (claim0 ∧ claim1) :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms ExposureLaw.chord
#print axioms ExposureLaw.taylor
#print axioms VirialLaw.clockHessian
#print axioms DriftLaw.curvature
#print axioms DriftLaw.energyScale
#print axioms DriftLaw.cubicScale
#print axioms PendulumLaw.balanced
#print axioms DriftLaw.recenter
#print axioms PhaseLaw.tube
#print axioms PhaseLaw.tune
#print axioms PhaseLaw.mix
#print axioms PhaseLaw.project
#print axioms PhaseLaw.readout
#print axioms PhaseLaw.signs
#print axioms PhaseLaw.caps
#print axioms PhaseLaw.single
#print axioms PhaseLaw.conflict
#print axioms PhaseLaw.Cut.reject
#print axioms PhaseLaw.cover
