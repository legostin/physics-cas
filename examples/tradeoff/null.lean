-- Exact conditional optimum if present. Failed allocations apply only to the sampled weights.
import PhysicsCAS.Tradeoff

noncomputable section
namespace Generated
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

def rawN (x0 x1 x2 : ℝ) := (4 : ℝ) * x0 * x1

def rawD (x0 x1 x2 : ℝ) := (1 : ℝ) * x0^2 +
    (-2 : ℝ) * x0 * x1 +
    (1 : ℝ) * x1^2 +
    (1 : ℝ) * x2^2

theorem sample : rawD 1 1 0 = (0 : ℝ) ∧ (0 : ℝ) ≤ 0 ∧ 0 ≤ (1 : ℝ) ∧ 0 ≤ (1 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ 0 < (1 : ℝ)+(1 : ℝ)+(0 : ℝ) := by
  norm_num [rawD]

theorem constraints :
    (rawD 1 1 0 = (0 : ℝ) ∧ (0 : ℝ) ≤ 0 ∧ 0 ≤ (1 : ℝ) ∧ 0 ≤ (1 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ 0 < (1 : ℝ)+(1 : ℝ)+(0 : ℝ)) :=
  sample

end Generated

#print axioms Generated.constraints
#print axioms GaugeCurve.basePos
#print axioms GaugeCurve.normalize
#print axioms GaugeCurve.allowance
#print axioms GaugeCurve.estimate
#print axioms GaugeCurve.combine
#print axioms GaugeCurve.state
#print axioms GaugeCurve.tangentLine
#print axioms GaugeCurve.at190
#print axioms GaugeCurve.productBounds
#print axioms Tradeoff.simplifyProduct
#print axioms Tradeoff.productMass
#print axioms Tradeoff.asDeficit
#print axioms Tradeoff.assemble
#print axioms Tradeoff.fromSlice
#print axioms Tradeoff.fromSign
