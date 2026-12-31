-- Exact failing value of the form. A model witness need not be a physical state.
import PhysicsCAS.Ceiling

noncomputable section
namespace Generated
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false

def fRoot (x0 x1 x2 x3 : ℝ) :=
    (348819/67228 : ℝ) * x0^3 +
    (1175585/67228 : ℝ) * x0^2 * x1 +
    (-156972/16807 : ℝ) * x0^2 * x2 +
    (208841/33614 : ℝ) * x0^2 * x3 +
    (291024/16807 : ℝ) * x0 * x1^2 +
    (-480888/16807 : ℝ) * x0 * x1 * x2 +
    (764559/33614 : ℝ) * x0 * x1 * x3 +
    (-362713/16807 : ℝ) * x0 * x2^2 +
    (244747/16807 : ℝ) * x0 * x2 * x3 +
    (158735/33614 : ℝ) * x0 * x3^2 +
    (53680/16807 : ℝ) * x1^3 +
    (-211780/16807 : ℝ) * x1^2 * x2 +
    (391124/16807 : ℝ) * x1^2 * x3 +
    (317833/16807 : ℝ) * x1 * x2^2 +
    (861159/16807 : ℝ) * x1 * x2 * x3 +
    (377593/33614 : ℝ) * x1 * x3^2 +
    (600100/16807 : ℝ) * x2^3 +
    (711164/16807 : ℝ) * x2^2 * x3 +
    (237422/16807 : ℝ) * x2 * x3^2 +
    (24336/16807 : ℝ) * x3^3

theorem constraints : fRoot 2 0 1 0 = (-55576/16807 : ℝ) ∧ EnergyLimit.form (97 : ℝ) 2 0 1 0 = (-55576/16807 : ℝ) ∧ (-55576/16807 : ℝ) ≤ 0 ∧ 0 ≤ (2 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ 0 ≤ (1 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ 0 < (2 : ℝ)+(0 : ℝ)+(1 : ℝ)+(0 : ℝ) := by
  norm_num [fRoot,EnergyLimit.form]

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
