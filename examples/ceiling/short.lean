-- A single evaluation only. No sign result.
import PhysicsCAS.Ceiling

noncomputable section
namespace Generated
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false

def fRoot (x0 x1 x2 x3 : ℝ) :=
    (24515/4608 : ℝ) * x0^3 +
    (9335/512 : ℝ) * x0^2 * x1 +
    (-3365/384 : ℝ) * x0^2 * x2 +
    (1885/288 : ℝ) * x0^2 * x3 +
    (3605/192 : ℝ) * x0 * x1^2 +
    (-3319/128 : ℝ) * x0 * x1 * x2 +
    (55541/2304 : ℝ) * x0 * x1 * x3 +
    (-7703/384 : ℝ) * x0 * x2^2 +
    (18289/1152 : ℝ) * x0 * x2 * x3 +
    (23111/4608 : ℝ) * x0 * x3^2 +
    (4819/1152 : ℝ) * x1^3 +
    (-1811/192 : ℝ) * x1^2 * x2 +
    (28477/1152 : ℝ) * x1^2 * x3 +
    (8785/384 : ℝ) * x1 * x2^2 +
    (62759/1152 : ℝ) * x1 * x2 * x3 +
    (54811/4608 : ℝ) * x1 * x3^2 +
    (5399/144 : ℝ) * x2^3 +
    (25577/576 : ℝ) * x2^2 * x3 +
    (2147/144 : ℝ) * x2 * x3^2 +
    (1183/768 : ℝ) * x3^3

theorem constraints : fRoot 1 1 1 1 = (3939/16 : ℝ) ∧ EnergyLimit.form (96 : ℝ) 1 1 1 1 = (3939/16 : ℝ) := by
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
