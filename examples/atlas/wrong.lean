-- Compiled equalities and speed witnesses. The construction of the pencil is external.
import PhysicsCAS.Atlas

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, ((20 : ℝ) * z3 = (-1 : ℝ)) →
    ((40 : ℝ) * z3 = (-1 : ℝ)) →
    (0 : ℝ) = 1

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 z3 z4 z5 h0 h1
  linear_combination (-2 : ℝ) * h0 + (1 : ℝ) * h1

theorem constraints : claim0 :=
  check0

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
