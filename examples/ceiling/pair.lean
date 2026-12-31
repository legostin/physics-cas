-- Full orthant, including boundary faces. Strict signs exclude the origin.
import PhysicsCAS.Ceiling

noncomputable section
namespace Generated
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false

def fRoot (x0 x1 : ℝ) :=
    (1 : ℝ) * x0^2 +
    (-11/10 : ℝ) * x0 * x1 +
    (1 : ℝ) * x1^2

def fRootL (x0 x1 : ℝ) :=
    (1 : ℝ) * x0^2 +
    (9/10 : ℝ) * x0 * x1 +
    (9/10 : ℝ) * x1^2

theorem proofRootL (x0 x1 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (hn : 0 < x0+x1) :
    0 < fRootL x0 x1 := by
  unfold fRootL
  have nz : 0 < x0 ∨ 0 < x1 := by
    by_contra! h
    linarith
  have hp : 0 < (1 : ℝ) * x0^2 +
    (9/10 : ℝ) * x1^2 := by
    rcases nz with h | h <;> positivity
  have hq : 0 ≤ (9/10 : ℝ) * x0 * x1 := by positivity
  convert add_pos_of_pos_of_nonneg hp hq using 1
  ring

def fRootR (x0 x1 : ℝ) :=
    (9/10 : ℝ) * x0^2 +
    (9/10 : ℝ) * x0 * x1 +
    (1 : ℝ) * x1^2

theorem proofRootR (x0 x1 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (hn : 0 < x0+x1) :
    0 < fRootR x0 x1 := by
  unfold fRootR
  have nz : 0 < x0 ∨ 0 < x1 := by
    by_contra! h
    linarith
  have hp : 0 < (9/10 : ℝ) * x0^2 +
    (1 : ℝ) * x1^2 := by
    rcases nz with h | h <;> positivity
  have hq : 0 ≤ (9/10 : ℝ) * x0 * x1 := by positivity
  convert add_pos_of_pos_of_nonneg hp hq using 1
  ring

theorem proofRoot (x0 x1 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (hn : 0 < x0+x1) :
    0 < fRoot x0 x1 := by
  rcases le_total (1*x1) (1*x0) with cut | cut
  · have e : fRoot x0 x1 = fRootL (x0 - 1*(x1/1)) (x1/1) := by
      unfold fRoot fRootL
      ring
    rw [e]
    apply proofRootL <;> linarith
  · have e : fRoot x0 x1 = fRootR (x0/1) (x1 - 1*(x0/1)) := by
      unfold fRoot fRootR
      ring
    rw [e]
    apply proofRootR <;> linarith

theorem constraints (x0 x1 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (hn : 0 < x0+x1) :
    0 < fRoot x0 x1 := proofRoot x0 x1 h0 h1 hn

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
