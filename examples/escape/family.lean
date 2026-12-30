-- The Mellin inequality and the finite game are independent of the numerical shell algorithm.
-- Test the recorded endpoints and primal/dual arithmetic. Lattice counting is external.
import PhysicsCAS.Escape

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

def claim0 : Prop :=
  99*(100/99:ℚ)=50*(2:ℚ) ∧
  50*(5148/25:ℚ)=99*104 ∧
  (100/99:ℚ)<104

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  (99:ℚ)*(1/99:ℚ)=1

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

theorem constraints : (claim0 ∧ claim1) :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms SubsetMeans.support
#print axioms SubsetMeans.compare
#print axioms SubsetMeans.balance
#print axioms SubsetMeans.centered
#print axioms SubsetMeans.omitted
#print axioms SubsetMeans.recount
#print axioms SubsetMeans.bound
#print axioms ShapeBound.product
#print axioms ShapeBound.aligned
#print axioms ShapeBound.major
#print axioms ShapeBound.global
#print axioms ShapeBound.stabilize
#print axioms ShapeBound.sharp
#print axioms EscapeLaw.factors
#print axioms EscapeLaw.reduction
#print axioms EscapeLaw.threshold
#print axioms EscapeLaw.insufficient
#print axioms EscapeLaw.dual
#print axioms EscapeLaw.jensen
#print axioms MellinBox.gamma
#print axioms MellinBox.expand
#print axioms MellinBox.transform
#print axioms MellinBox.mass
#print axioms RadialSeries.monotone
#print axioms RadialSeries.uniform
#print axioms RadialSeries.bound
#print axioms RadialSeries.convergence
#print axioms Rectangular.gamma
#print axioms Rectangular.converge
#print axioms Rectangular.center
#print axioms Rectangular.at_zero
#print axioms Rectangular.stable
#print axioms Rectangular.unstable
