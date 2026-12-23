-- Compiled equalities and speed witnesses. The construction of the pencil is external.
import PhysicsCAS.Atlas

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ((40 : ℝ) * (-1/40 : ℝ) + (40 : ℝ) * (1/40 : ℝ) + (40 : ℝ) * (-1/40 : ℝ)) = (-1 : ℝ) ∧
    ((40 : ℝ) * (1/2 : ℝ) + (40 : ℝ) * (1/2 : ℝ)) = (40 : ℝ) ∧
    ((0 : ℝ)) = (0 : ℝ) ∧
    ((40 : ℝ) * (-1/40 : ℝ)) = (-1 : ℝ) ∧
    ((40 : ℝ) * (1/2 : ℝ)) = (20 : ℝ) ∧
    ((0 : ℝ)) = (0 : ℝ) ∧
    ((40 : ℝ) * (-1/40 : ℝ)) = (-1 : ℝ) ∧
    ((40 : ℝ) * (1/2 : ℝ)) = (20 : ℝ) ∧
    ((0 : ℝ)) = (0 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, ((40 : ℝ) * z3 + (40 : ℝ) * z4 + (40 : ℝ) * z5 = (-1 : ℝ)) →
    ((40 : ℝ) * z1 + (40 : ℝ) * z2 = (40 : ℝ)) →
    ((40 : ℝ) * z0 = (0 : ℝ)) →
    ((40 : ℝ) * z3 = (-1 : ℝ)) →
    ((40 : ℝ) * z1 = (20 : ℝ)) →
    ((40 : ℝ) * z5 = (-1 : ℝ)) →
    z0 = (0 : ℝ) ∧ z1 = (1/2 : ℝ) ∧ z2 = (1/2 : ℝ) ∧ z3 = (-1/40 : ℝ) ∧ z4 = (1/40 : ℝ) ∧ z5 = (-1/40 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2 h3 h4 h5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (1/40 : ℝ) * h2
  · linear_combination (1/40 : ℝ) * h4
  · linear_combination (1/40 : ℝ) * h1 + (-1/40 : ℝ) * h4
  · linear_combination (1/40 : ℝ) * h3
  · linear_combination (1/40 : ℝ) * h0 + (-1/40 : ℝ) * h3 + (-1/40 : ℝ) * h5
  · linear_combination (1/40 : ℝ) * h5

theorem constraints : claim0 ∧ claim1 :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms Atlas.integrate
#print axioms Atlas.mass
#print axioms Atlas.obstruction
#print axioms Atlas.short
#print axioms Atlas.subtract
#print axioms Atlas.sector
#print axioms Atlas.wedge
#print axioms Atlas.bothSigns
