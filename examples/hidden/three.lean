-- Compiled linear systems and sufficient bounds. Field reduction is external.
import PhysicsCAS.Hidden

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 : ℝ, ((-1 : ℝ) * z0 + (1 : ℝ) * z2 = (0 : ℝ)) →
    ((2 : ℝ) * z1 + (2 : ℝ) * z2 = (0 : ℝ)) →
    ((1 : ℝ) * z0 + (1 : ℝ) * z2 = (0 : ℝ)) →
    z0 = (0 : ℝ) ∧ z1 = (0 : ℝ) ∧ z2 = (0 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-1/2 : ℝ) * h0 + (1/2 : ℝ) * h2
  · linear_combination (-1/2 : ℝ) * h0 + (1/2 : ℝ) * h1 + (-1/2 : ℝ) * h2
  · linear_combination (1/2 : ℝ) * h0 + (1/2 : ℝ) * h2

def claim1 : Prop :=
  (-1/2 : ℝ) * (-1 : ℝ) + (1/2 : ℝ) * (1 : ℝ) = (1 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (-1/2 : ℝ) * (1 : ℝ) + (1/2 : ℝ) * (1 : ℝ) = (0 : ℝ) ∧
    (-1/2 : ℝ) * (-1 : ℝ) + (-1/2 : ℝ) * (1 : ℝ) = (0 : ℝ) ∧
    (1/2 : ℝ) * (2 : ℝ) = (1 : ℝ) ∧
    (-1/2 : ℝ) * (1 : ℝ) + (1/2 : ℝ) * (2 : ℝ) + (-1/2 : ℝ) * (1 : ℝ) = (0 : ℝ) ∧
    (1/2 : ℝ) * (-1 : ℝ) + (1/2 : ℝ) * (1 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (1/2 : ℝ) * (1 : ℝ) + (1/2 : ℝ) * (1 : ℝ) = (1 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

theorem constraints : claim0 ∧ claim1 :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms Hidden.midpoint
#print axioms Hidden.scale
#print axioms Hidden.ray
#print axioms Hidden.threshold
#print axioms Hidden.absorb
#print axioms Hidden.cone
#print axioms Hidden.energy
