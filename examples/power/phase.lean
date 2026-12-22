-- Frequency obstructions, signed contrasts, identities and calibration duals.
-- Action compilation, LP box enclosures, coverage and selection are external.
import PhysicsCAS.Power

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 : ℝ, ((1 : ℝ) * z1^1 + (1 : ℝ)) * ((1 : ℝ) * z1^4 + (-111/8 : ℝ) * z1^3 + (16481/256 : ℝ) * z1^2 + (-443/4 : ℝ) * z1^1 + (64 : ℝ)) = ((1 : ℝ) * z1^1 + (1 : ℝ)) * ((1 : ℝ) * z1^4 + (-111/8 : ℝ) * z1^3 + (16481/256 : ℝ) * z1^2 + (-443/4 : ℝ) * z1^1 + (64 : ℝ))

private theorem check0 : claim0 := by
  unfold claim0
  intros
  ring

def claim1 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-1 : ℝ) * z0 ≤ (-1/2 : ℝ) →
  (-1 : ℝ) * z1 ≤ (1/50 : ℝ) →
  (-1 : ℝ) * z2 ≤ (-1/2 : ℝ) →
  (1 : ℝ) * z3 ≤ (1/50 : ℝ) →
  (624/883 : ℝ) * z0 + (1 : ℝ) * z1 + (688/2649 : ℝ) * z2 + (-1 : ℝ) * z3 ≤ (1/50 : ℝ) →
  False

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 z2 z3 h0 h1 h2 h3 h4
  apply (not_le.mpr (show (-56053/525350 : ℝ) < 0 by norm_num))
  linear_combination (1872/10507 : ℝ) * h0 + (2649/10507 : ℝ) * h1 + (688/10507 : ℝ) * h2 + (2649/10507 : ℝ) * h3 + (2649/10507 : ℝ) * h4

theorem constraints : (claim0 ∧ claim1) :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms Power.modulus
#print axioms Power.strip
#print axioms Power.paired
#print axioms Power.clear
#print axioms Power.obstruction
