-- Exact conditional optimum if present. Failed allocations apply only to the sampled weights.
import PhysicsCAS.Tradeoff

noncomputable section
namespace Generated
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

def rawN (x0 x1 x2 : ℝ) := (4 : ℝ) * x0 * x1

def rawD (x0 x1 x2 : ℝ) := (1 : ℝ) * x0^2 +
    (2 : ℝ) * x0 * x1 +
    (2 : ℝ) * x0 * x2 +
    (1 : ℝ) * x1^2 +
    (2 : ℝ) * x1 * x2 +
    (1 : ℝ) * x2^2

def fDen (x0 x1 x2 : ℝ) :=
    (1 : ℝ) * x0^2 +
    (2 : ℝ) * x0 * x1 +
    (2 : ℝ) * x0 * x2 +
    (1 : ℝ) * x1^2 +
    (2 : ℝ) * x1 * x2 +
    (1 : ℝ) * x2^2

theorem proofDen (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hn : 0 < x0+x1+x2) :
    0 < fDen x0 x1 x2 := by
  unfold fDen
  have nz : 0 < x0 ∨ 0 < x1 ∨ 0 < x2 := by
    by_contra! h
    linarith
  have hp : 0 < (1 : ℝ) * x0^2 +
    (1 : ℝ) * x1^2 +
    (1 : ℝ) * x2^2 := by
    rcases nz with h | h | h <;> positivity
  have hq : 0 ≤ (2 : ℝ) * x0 * x1 +
    (2 : ℝ) * x0 * x2 +
    (2 : ℝ) * x1 * x2 := by positivity
  convert add_pos_of_pos_of_nonneg hp hq using 1
  ring

theorem den : ∀ x0 x1 x2 : ℝ, 0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 < x0+x1+x2 → 0 < rawD x0 x1 x2 := by
  exact proofDen

theorem excluded0 : rawN (2 : ℝ) (0 : ℝ) (1 : ℝ) / rawD (2 : ℝ) (0 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded1 : rawN (0 : ℝ) (2 : ℝ) (1 : ℝ) / rawD (0 : ℝ) (2 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded3 : rawN (4/3 : ℝ) (2/3 : ℝ) (1 : ℝ) / rawD (4/3 : ℝ) (2/3 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded4 : rawN (2/3 : ℝ) (4/3 : ℝ) (1 : ℝ) / rawD (2/3 : ℝ) (4/3 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) := by
  norm_num [rawN,rawD]

theorem constraints :
    (∀ x0 x1 x2 : ℝ, 0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 < x0+x1+x2 → 0 < rawD x0 x1 x2) ∧
    (rawN (2 : ℝ) (0 : ℝ) (1 : ℝ) / rawD (2 : ℝ) (0 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ)) ∧
    (rawN (0 : ℝ) (2 : ℝ) (1 : ℝ) / rawD (0 : ℝ) (2 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ)) ∧
    (rawN (4/3 : ℝ) (2/3 : ℝ) (1 : ℝ) / rawD (4/3 : ℝ) (2/3 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ)) ∧
    (rawN (2/3 : ℝ) (4/3 : ℝ) (1 : ℝ) / rawD (2/3 : ℝ) (4/3 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ)) :=
  ⟨den, excluded0, excluded1, excluded3, excluded4⟩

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
