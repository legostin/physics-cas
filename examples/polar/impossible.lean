-- Rational witnesses for the compiled response problem. The reduction is external.
import PhysicsCAS.Polar

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (9/40 : ℝ) * ((9/40 : ℝ) * (4669/20 : ℝ) * (4669/20 : ℝ) + (9/40 : ℝ) * (1 : ℝ) * (1 : ℝ)) - ((4669/20 : ℝ) * (9/40 : ℝ) + (1 : ℝ) * (1/100 : ℝ))^2 = (-1 : ℝ) ∧ (-1 : ℝ) < 0

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (0 : ℝ) ≤ (9/40 : ℝ) * z1 * z1 + (9/40 : ℝ) * z3 * z3

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 z2 z3
  apply sub_nonneg.mp
  rw [show ((9/40 : ℝ) * z1 * z1 + (9/40 : ℝ) * z3 * z3) - ((0 : ℝ)) = (9/40 : ℝ) * ((1 : ℝ) * z1)^2 + (9/40 : ℝ) * ((1 : ℝ) * z3)^2 by ring]
  positivity

theorem constraints : claim0 ∧ claim1 :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms Polar.ellipsoid
#print axioms Polar.endpoint
#print axioms Polar.minimax
#print axioms Polar.circle
#print axioms Polar.spectrum
