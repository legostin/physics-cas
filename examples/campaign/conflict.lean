-- Compiled rational systems, separating bounds and feasible points.
-- Enumeration, input conversion and the physical model are external.
import PhysicsCAS.Campaign

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 : ℝ, (-1 : ℝ) * z0 ≤ (-2076421190 : ℝ) →
  (-1 : ℝ) * z1 ≤ (-1609181250 : ℝ) →
  (1 : ℝ) * z0 + (1 : ℝ) * z1 ≤ (3685602280 : ℝ) →
  (0 : ℝ) ≤ (-160/3 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 h0 h1 h2
  linear_combination (1/3 : ℝ) * h0 + (1/3 : ℝ) * h1 + (1/3 : ℝ) * h2

def claim1 : Prop :=
  (-160/3 : ℝ) < 0

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

theorem constraints : (claim0 ∧ claim1) :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms Campaign.completion
#print axioms Campaign.intervals
#print axioms Campaign.error
#print axioms Campaign.separate
#print axioms Campaign.star
