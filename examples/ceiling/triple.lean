-- Exact failing value of the form. A model witness need not be a physical state.
import PhysicsCAS.Ceiling

noncomputable section
namespace Generated
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false

def fRoot (x0 x1 x2 : ℝ) :=
    (1 : ℝ) * x0^2 +
    (-11/10 : ℝ) * x0 * x1 +
    (-11/10 : ℝ) * x0 * x2 +
    (1 : ℝ) * x1^2 +
    (-11/10 : ℝ) * x1 * x2 +
    (1 : ℝ) * x2^2

theorem constraints : fRoot 1 1 1 = (-3/10 : ℝ) ∧ (-3/10 : ℝ) ≤ 0 ∧ 0 ≤ (1 : ℝ) ∧ 0 ≤ (1 : ℝ) ∧ 0 ≤ (1 : ℝ) ∧ 0 < (1 : ℝ)+(1 : ℝ)+(1 : ℝ) := by
  norm_num [fRoot]

end Generated

#print axioms Generated.constraints
#print axioms ScaleCurvature.derivative
#print axioms ScaleCurvature.profileEq
#print axioms ScaleCurvature.mixed
#print axioms ScaleCurvature.identities
#print axioms ScaleCurvature.direction
#print axioms ScaleCurvature.restriction
#print axioms WindingTrial.sandwich
#print axioms WindingTrial.compare
#print axioms WindingTrial.comparison
#print axioms WindingTrial.majorant
#print axioms WindingTrial.slopeUpper
#print axioms WindingTrial.pressure
#print axioms WindingTrial.both
#print axioms WindingTrial.bound
#print axioms WindingTrial.commute
#print axioms WindingTrial.volume
#print axioms WindingTrial.moved
#print axioms WindingTrial.toState
#print axioms WindingTrial.regular
#print axioms CeilingBudget.restrictGap
#print axioms CeilingBudget.limit
#print axioms CeilingBudget.cubic
#print axioms EnergyLimit.reduce
#print axioms EnergyLimit.reduced
#print axioms EnergyLimit.sufficient
#print axioms EnergyLimit.boundAt
#print axioms LeadingFields.vol
#print axioms LeadingFields.value
#print axioms LeadingFields.pull
#print axioms LeadingFields.shearTest
#print axioms LeadingFields.scales
#print axioms LeadingFields.orbital
#print axioms LeadingFields.well
#print axioms LeadingFields.winding
#print axioms LeadingFields.limit
#print axioms LeadingFields.sliceLimit
#print axioms OddLattice.least
#print axioms OddLattice.nz
#print axioms OddLattice.one
#print axioms OddLattice.five
#print axioms OddLattice.coordinate
#print axioms OddLattice.fibre
#print axioms OddLattice.linear
#print axioms OddLattice.converges
#print axioms Ceiling.fromSign
#print axioms Ceiling.frontier
#print axioms Ceiling.fromSlice
#print axioms Ceiling.ten
#print axioms Ceiling.descend
#print axioms Ceiling.obstruction
