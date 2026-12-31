-- Full orthant, including boundary faces. Strict signs exclude the origin.
import PhysicsCAS.Ceiling

noncomputable section
namespace Generated
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false

def fRoot (x0 x1 x2 : ℝ) :=
    (1 : ℝ) * x0^2 +
    (-9/10 : ℝ) * x0 * x1 +
    (-9/10 : ℝ) * x0 * x2 +
    (1 : ℝ) * x1^2 +
    (-9/10 : ℝ) * x1 * x2 +
    (1 : ℝ) * x2^2

def fRootL (x0 x1 x2 : ℝ) :=
    (1 : ℝ) * x0^2 +
    (11/10 : ℝ) * x0 * x1 +
    (-9/10 : ℝ) * x0 * x2 +
    (11/10 : ℝ) * x1^2 +
    (-9/5 : ℝ) * x1 * x2 +
    (1 : ℝ) * x2^2

def fRootLL (x0 x1 x2 : ℝ) :=
    (1 : ℝ) * x0^2 +
    (11/10 : ℝ) * x0 * x1 +
    (1/5 : ℝ) * x0 * x2 +
    (11/10 : ℝ) * x1^2 +
    (2/5 : ℝ) * x1 * x2 +
    (3/10 : ℝ) * x2^2

theorem proofRootLL (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hn : 0 < x0+x1+x2) :
    0 < fRootLL x0 x1 x2 := by
  unfold fRootLL
  have nz : 0 < x0 ∨ 0 < x1 ∨ 0 < x2 := by
    by_contra! h
    linarith
  have hp : 0 < (1 : ℝ) * x0^2 +
    (11/10 : ℝ) * x1^2 +
    (3/10 : ℝ) * x2^2 := by
    rcases nz with h | h | h <;> positivity
  have hq : 0 ≤ (11/10 : ℝ) * x0 * x1 +
    (1/5 : ℝ) * x0 * x2 +
    (2/5 : ℝ) * x1 * x2 := by positivity
  convert add_pos_of_pos_of_nonneg hp hq using 1
  ring

def fRootLR (x0 x1 x2 : ℝ) :=
    (1 : ℝ) * x0^2 +
    (1/5 : ℝ) * x0 * x1 +
    (-9/10 : ℝ) * x0 * x2 +
    (3/10 : ℝ) * x1^2 +
    (1/5 : ℝ) * x1 * x2 +
    (1 : ℝ) * x2^2

def fRootLRL (x0 x1 x2 : ℝ) :=
    (1 : ℝ) * x0^2 +
    (1/5 : ℝ) * x0 * x1 +
    (11/10 : ℝ) * x0 * x2 +
    (3/10 : ℝ) * x1^2 +
    (2/5 : ℝ) * x1 * x2 +
    (11/10 : ℝ) * x2^2

theorem proofRootLRL (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hn : 0 < x0+x1+x2) :
    0 < fRootLRL x0 x1 x2 := by
  unfold fRootLRL
  have nz : 0 < x0 ∨ 0 < x1 ∨ 0 < x2 := by
    by_contra! h
    linarith
  have hp : 0 < (1 : ℝ) * x0^2 +
    (3/10 : ℝ) * x1^2 +
    (11/10 : ℝ) * x2^2 := by
    rcases nz with h | h | h <;> positivity
  have hq : 0 ≤ (1/5 : ℝ) * x0 * x1 +
    (11/10 : ℝ) * x0 * x2 +
    (2/5 : ℝ) * x1 * x2 := by positivity
  convert add_pos_of_pos_of_nonneg hp hq using 1
  ring

def fRootLRR (x0 x1 x2 : ℝ) :=
    (11/10 : ℝ) * x0^2 +
    (2/5 : ℝ) * x0 * x1 +
    (11/10 : ℝ) * x0 * x2 +
    (3/10 : ℝ) * x1^2 +
    (1/5 : ℝ) * x1 * x2 +
    (1 : ℝ) * x2^2

theorem proofRootLRR (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hn : 0 < x0+x1+x2) :
    0 < fRootLRR x0 x1 x2 := by
  unfold fRootLRR
  have nz : 0 < x0 ∨ 0 < x1 ∨ 0 < x2 := by
    by_contra! h
    linarith
  have hp : 0 < (11/10 : ℝ) * x0^2 +
    (3/10 : ℝ) * x1^2 +
    (1 : ℝ) * x2^2 := by
    rcases nz with h | h | h <;> positivity
  have hq : 0 ≤ (2/5 : ℝ) * x0 * x1 +
    (11/10 : ℝ) * x0 * x2 +
    (1/5 : ℝ) * x1 * x2 := by positivity
  convert add_pos_of_pos_of_nonneg hp hq using 1
  ring

theorem proofRootLR (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hn : 0 < x0+x1+x2) :
    0 < fRootLR x0 x1 x2 := by
  rcases le_total (1*x2) (1*x0) with cut | cut
  · have e : fRootLR x0 x1 x2 = fRootLRL (x0 - 1*(x2/1)) x1 (x2/1) := by
      unfold fRootLR fRootLRL
      ring
    rw [e]
    apply proofRootLRL <;> linarith
  · have e : fRootLR x0 x1 x2 = fRootLRR (x0/1) x1 (x2 - 1*(x0/1)) := by
      unfold fRootLR fRootLRR
      ring
    rw [e]
    apply proofRootLRR <;> linarith

theorem proofRootL (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hn : 0 < x0+x1+x2) :
    0 < fRootL x0 x1 x2 := by
  rcases le_total (1*x2) (1*x1) with cut | cut
  · have e : fRootL x0 x1 x2 = fRootLL x0 (x1 - 1*(x2/1)) (x2/1) := by
      unfold fRootL fRootLL
      ring
    rw [e]
    apply proofRootLL <;> linarith
  · have e : fRootL x0 x1 x2 = fRootLR x0 (x1/1) (x2 - 1*(x1/1)) := by
      unfold fRootL fRootLR
      ring
    rw [e]
    apply proofRootLR <;> linarith

def fRootR (x0 x1 x2 : ℝ) :=
    (11/10 : ℝ) * x0^2 +
    (11/10 : ℝ) * x0 * x1 +
    (-9/5 : ℝ) * x0 * x2 +
    (1 : ℝ) * x1^2 +
    (-9/10 : ℝ) * x1 * x2 +
    (1 : ℝ) * x2^2

def fRootRL (x0 x1 x2 : ℝ) :=
    (11/10 : ℝ) * x0^2 +
    (11/10 : ℝ) * x0 * x1 +
    (2/5 : ℝ) * x0 * x2 +
    (1 : ℝ) * x1^2 +
    (1/5 : ℝ) * x1 * x2 +
    (3/10 : ℝ) * x2^2

theorem proofRootRL (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hn : 0 < x0+x1+x2) :
    0 < fRootRL x0 x1 x2 := by
  unfold fRootRL
  have nz : 0 < x0 ∨ 0 < x1 ∨ 0 < x2 := by
    by_contra! h
    linarith
  have hp : 0 < (11/10 : ℝ) * x0^2 +
    (1 : ℝ) * x1^2 +
    (3/10 : ℝ) * x2^2 := by
    rcases nz with h | h | h <;> positivity
  have hq : 0 ≤ (11/10 : ℝ) * x0 * x1 +
    (2/5 : ℝ) * x0 * x2 +
    (1/5 : ℝ) * x1 * x2 := by positivity
  convert add_pos_of_pos_of_nonneg hp hq using 1
  ring

def fRootRR (x0 x1 x2 : ℝ) :=
    (3/10 : ℝ) * x0^2 +
    (1/5 : ℝ) * x0 * x1 +
    (1/5 : ℝ) * x0 * x2 +
    (1 : ℝ) * x1^2 +
    (-9/10 : ℝ) * x1 * x2 +
    (1 : ℝ) * x2^2

def fRootRRL (x0 x1 x2 : ℝ) :=
    (3/10 : ℝ) * x0^2 +
    (1/5 : ℝ) * x0 * x1 +
    (2/5 : ℝ) * x0 * x2 +
    (1 : ℝ) * x1^2 +
    (11/10 : ℝ) * x1 * x2 +
    (11/10 : ℝ) * x2^2

theorem proofRootRRL (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hn : 0 < x0+x1+x2) :
    0 < fRootRRL x0 x1 x2 := by
  unfold fRootRRL
  have nz : 0 < x0 ∨ 0 < x1 ∨ 0 < x2 := by
    by_contra! h
    linarith
  have hp : 0 < (3/10 : ℝ) * x0^2 +
    (1 : ℝ) * x1^2 +
    (11/10 : ℝ) * x2^2 := by
    rcases nz with h | h | h <;> positivity
  have hq : 0 ≤ (1/5 : ℝ) * x0 * x1 +
    (2/5 : ℝ) * x0 * x2 +
    (11/10 : ℝ) * x1 * x2 := by positivity
  convert add_pos_of_pos_of_nonneg hp hq using 1
  ring

def fRootRRR (x0 x1 x2 : ℝ) :=
    (3/10 : ℝ) * x0^2 +
    (2/5 : ℝ) * x0 * x1 +
    (1/5 : ℝ) * x0 * x2 +
    (11/10 : ℝ) * x1^2 +
    (11/10 : ℝ) * x1 * x2 +
    (1 : ℝ) * x2^2

theorem proofRootRRR (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hn : 0 < x0+x1+x2) :
    0 < fRootRRR x0 x1 x2 := by
  unfold fRootRRR
  have nz : 0 < x0 ∨ 0 < x1 ∨ 0 < x2 := by
    by_contra! h
    linarith
  have hp : 0 < (3/10 : ℝ) * x0^2 +
    (11/10 : ℝ) * x1^2 +
    (1 : ℝ) * x2^2 := by
    rcases nz with h | h | h <;> positivity
  have hq : 0 ≤ (2/5 : ℝ) * x0 * x1 +
    (1/5 : ℝ) * x0 * x2 +
    (11/10 : ℝ) * x1 * x2 := by positivity
  convert add_pos_of_pos_of_nonneg hp hq using 1
  ring

theorem proofRootRR (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hn : 0 < x0+x1+x2) :
    0 < fRootRR x0 x1 x2 := by
  rcases le_total (1*x2) (1*x1) with cut | cut
  · have e : fRootRR x0 x1 x2 = fRootRRL x0 (x1 - 1*(x2/1)) (x2/1) := by
      unfold fRootRR fRootRRL
      ring
    rw [e]
    apply proofRootRRL <;> linarith
  · have e : fRootRR x0 x1 x2 = fRootRRR x0 (x1/1) (x2 - 1*(x1/1)) := by
      unfold fRootRR fRootRRR
      ring
    rw [e]
    apply proofRootRRR <;> linarith

theorem proofRootR (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hn : 0 < x0+x1+x2) :
    0 < fRootR x0 x1 x2 := by
  rcases le_total (1*x2) (1*x0) with cut | cut
  · have e : fRootR x0 x1 x2 = fRootRL (x0 - 1*(x2/1)) x1 (x2/1) := by
      unfold fRootR fRootRL
      ring
    rw [e]
    apply proofRootRL <;> linarith
  · have e : fRootR x0 x1 x2 = fRootRR (x0/1) x1 (x2 - 1*(x0/1)) := by
      unfold fRootR fRootRR
      ring
    rw [e]
    apply proofRootRR <;> linarith

theorem proofRoot (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hn : 0 < x0+x1+x2) :
    0 < fRoot x0 x1 x2 := by
  rcases le_total (1*x1) (1*x0) with cut | cut
  · have e : fRoot x0 x1 x2 = fRootL (x0 - 1*(x1/1)) (x1/1) x2 := by
      unfold fRoot fRootL
      ring
    rw [e]
    apply proofRootL <;> linarith
  · have e : fRoot x0 x1 x2 = fRootR (x0/1) (x1 - 1*(x0/1)) x2 := by
      unfold fRoot fRootR
      ring
    rw [e]
    apply proofRootR <;> linarith

theorem constraints (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hn : 0 < x0+x1+x2) :
    0 < fRoot x0 x1 x2 := proofRoot x0 x1 x2 h0 h1 h2 hn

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
