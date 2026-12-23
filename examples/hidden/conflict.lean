-- Compiled linear systems and sufficient bounds. Field reduction is external.
import PhysicsCAS.Hidden

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 : ℝ, ((-1 : ℝ) * z0 + (1 : ℝ) * z2 = (1 : ℝ)) →
    ((-1 : ℝ) * z0 + (1 : ℝ) * z2 = (2 : ℝ)) →
    (0 : ℝ) = 1

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 h0 h1
  linear_combination (-1 : ℝ) * h0 + (1 : ℝ) * h1

theorem constraints : claim0 :=
  check0

end Generated
#print axioms Generated.constraints
#print axioms Hidden.midpoint
#print axioms Hidden.scale
#print axioms Hidden.ray
#print axioms Hidden.threshold
#print axioms Hidden.absorb
#print axioms Hidden.cone
#print axioms Hidden.energy
