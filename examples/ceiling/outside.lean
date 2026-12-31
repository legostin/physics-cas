-- Exact failing value of the form. A model witness need not be a physical state.
import PhysicsCAS.Ceiling

noncomputable section
namespace Generated
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false

def fRoot (x0 x1 x2 x3 : ℝ) :=
    (100030779149/19061104644 : ℝ) * x0^3 +
    (37746403835/2117900516 : ℝ) * x0^2 * x1 +
    (-14424410444/1588425387 : ℝ) * x0^2 * x2 +
    (30319264675/4765276161 : ℝ) * x0^2 * x3 +
    (28548812515/1588425387 : ℝ) * x0 * x1^2 +
    (-14511408250/529475129 : ℝ) * x0 * x1 * x2 +
    (111307367425/4765276161 : ℝ) * x0 * x1 * x3 +
    (-33193776245/1588425387 : ℝ) * x0 * x2^2 +
    (72207123250/4765276161 : ℝ) * x0 * x2 * x3 +
    (23131441250/4765276161 : ℝ) * x0 * x3^2 +
    (17340970390/4765276161 : ℝ) * x1^3 +
    (-17751152050/1588425387 : ℝ) * x1^2 * x2 +
    (114001883500/4765276161 : ℝ) * x1^2 * x3 +
    (32877374485/1588425387 : ℝ) * x1 * x2^2 +
    (251116937450/4765276161 : ℝ) * x1 * x2 * x3 +
    (54948508750/4765276161 : ℝ) * x1 * x3^2 +
    (173991826156/4765276161 : ℝ) * x2^3 +
    (206130075400/4765276161 : ℝ) * x2^2 * x3 +
    (68997805000/4765276161 : ℝ) * x2 * x3^2 +
    (2366000000/1588425387 : ℝ) * x3^3

theorem constraints : fRoot 13 0 7 0 = (-1972111491/2117900516 : ℝ) ∧ EnergyLimit.form (4827/50 : ℝ) 13 0 7 0 = (-1972111491/2117900516 : ℝ) ∧ (-1972111491/2117900516 : ℝ) ≤ 0 ∧ 0 ≤ (13 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ 0 ≤ (7 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ 0 < (13 : ℝ)+(0 : ℝ)+(7 : ℝ)+(0 : ℝ) := by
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
