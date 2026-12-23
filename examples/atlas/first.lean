-- Compiled equalities and speed witnesses. The construction of the pencil is external.
import PhysicsCAS.Atlas

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ((40 : ℝ) * (-1/40 : ℝ)) = (-1 : ℝ) ∧
    ((40 : ℝ) * (1/2 : ℝ)) = (20 : ℝ) ∧
    ((0 : ℝ)) = (0 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  ((0 : ℝ)) = (0 : ℝ) ∧
    ((0 : ℝ)) = (0 : ℝ) ∧
    ((0 : ℝ)) = (0 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  ((0 : ℝ)) = (0 : ℝ) ∧
    ((0 : ℝ)) = (0 : ℝ) ∧
    ((0 : ℝ)) = (0 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  ((0 : ℝ)) = (0 : ℝ) ∧
    ((0 : ℝ)) = (0 : ℝ) ∧
    ((0 : ℝ)) = (0 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 :=
  ⟨check0, check1, check2, check3⟩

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
