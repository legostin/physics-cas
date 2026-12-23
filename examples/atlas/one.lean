-- Compiled equalities and speed witnesses. The construction of the pencil is external.
import PhysicsCAS.Atlas

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  0 < (1 : ℝ) * (1/2 : ℝ) + (1 : ℝ) * (3/4 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  ∀ z0 z1 : ℝ, (3/14 : ℝ) * (z0^2 + z1^2) ≤ (1/2 : ℝ) * z0 * z0 + (-1 : ℝ) * z0 * z1 + (5/4 : ℝ) * z1 * z1

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1
  apply sub_nonneg.mp
  rw [show ((1/2 : ℝ) * z0 * z0 + (-1 : ℝ) * z0 * z1 + (5/4 : ℝ) * z1 * z1) - ((3/14 : ℝ) * (z0^2 + z1^2)) = (2/7 : ℝ) * ((1 : ℝ) * z0 + (-7/4 : ℝ) * z1)^2 + (9/56 : ℝ) * ((1 : ℝ) * z1)^2 by ring]
  positivity

def claim2 : Prop :=
  ∀ z0 z1 : ℝ, (4/9 : ℝ) * (z0^2 + z1^2) ≤ (1 : ℝ) * z0 * z0 + (-1 : ℝ) * z0 * z1 + (5/4 : ℝ) * z1 * z1

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 z1
  apply sub_nonneg.mp
  rw [show ((1 : ℝ) * z0 * z0 + (-1 : ℝ) * z0 * z1 + (5/4 : ℝ) * z1 * z1) - ((4/9 : ℝ) * (z0^2 + z1^2)) = (5/9 : ℝ) * ((1 : ℝ) * z0 + (-9/10 : ℝ) * z1)^2 + (16/45 : ℝ) * ((1 : ℝ) * z1)^2 by ring]
  positivity

def claim3 : Prop :=
  ∀ z0 z1 : ℝ, (0 : ℝ) ≤ (1/2 : ℝ) * z0 * z0

private theorem check3 : claim3 := by
  unfold claim3
  intro z0 z1
  apply sub_nonneg.mp
  rw [show ((1/2 : ℝ) * z0 * z0) - ((0 : ℝ)) = (1/2 : ℝ) * ((1 : ℝ) * z0)^2 by ring]
  positivity

def claim4 : Prop :=
  (1 : ℝ) * (1 : ℝ) + (-1/2 : ℝ) * (1 : ℝ) = (1/2 : ℝ) ∧
    (1 : ℝ) * (5/4 : ℝ) + (-1/2 : ℝ) * (1/2 : ℝ) = (1 : ℝ) ∧
    (-1/2 : ℝ) * (1 : ℝ) + (5/4 : ℝ) * (1 : ℝ) = (3/4 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 ∧ claim4 :=
  ⟨check0, check1, check2, check3, check4⟩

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
