-- Compiled equalities and speed witnesses. The construction of the pencil is external.
import PhysicsCAS.Atlas

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  0 < (1 : ℝ) * (19/20 : ℝ) + (1 : ℝ) * (19/20 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (4199/20240 : ℝ) * (z0^2 + z1^2 + z2^2 + z3^2) ≤ (3/4 : ℝ) * z0 * z0 + (1/5 : ℝ) * z0 * z1 + (3/4 : ℝ) * z1 * z1 + (19/20 : ℝ) * z2 * z2 + (19/20 : ℝ) * z3 * z3

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 z2 z3
  apply sub_nonneg.mp
  rw [show ((3/4 : ℝ) * z0 * z0 + (1/5 : ℝ) * z0 * z1 + (3/4 : ℝ) * z1 * z1 + (19/20 : ℝ) * z2 * z2 + (19/20 : ℝ) * z3 * z3) - ((4199/20240 : ℝ) * (z0^2 + z1^2 + z2^2 + z3^2)) = (10981/20240 : ℝ) * ((1 : ℝ) * z0 + (2024/10981 : ℝ) * z1)^2 + (23297157/44451088 : ℝ) * ((1 : ℝ) * z1)^2 + (15029/20240 : ℝ) * ((1 : ℝ) * z2)^2 + (15029/20240 : ℝ) * ((1 : ℝ) * z3)^2 by ring]
  positivity

def claim2 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (190/761 : ℝ) * (z0^2 + z1^2 + z2^2 + z3^2) ≤ (761/760 : ℝ) * z0 * z0 + (-39/380 : ℝ) * z0 * z1 + (761/760 : ℝ) * z1 * z1 + (761/760 : ℝ) * z2 * z2 + (39/380 : ℝ) * z2 * z3 + (761/760 : ℝ) * z3 * z3

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 z1 z2 z3
  apply sub_nonneg.mp
  rw [show ((761/760 : ℝ) * z0 * z0 + (-39/380 : ℝ) * z0 * z1 + (761/760 : ℝ) * z1 * z1 + (761/760 : ℝ) * z2 * z2 + (39/380 : ℝ) * z2 * z3 + (761/760 : ℝ) * z3 * z3) - ((190/761 : ℝ) * (z0^2 + z1^2 + z2^2 + z3^2)) = (434721/578360 : ℝ) * ((1 : ℝ) * z0 + (-9893/144907 : ℝ) * z1)^2 + (82500660/110274227 : ℝ) * ((1 : ℝ) * z1)^2 + (434721/578360 : ℝ) * ((1 : ℝ) * z2 + (9893/144907 : ℝ) * z3)^2 + (82500660/110274227 : ℝ) * ((1 : ℝ) * z3)^2 by ring]
  positivity

def claim3 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (0 : ℝ) ≤ (191/760 : ℝ) * z0 * z0 + (-23/76 : ℝ) * z0 * z1 + (191/760 : ℝ) * z1 * z1 + (39/760 : ℝ) * z2 * z2 + (39/380 : ℝ) * z2 * z3 + (39/760 : ℝ) * z3 * z3

private theorem check3 : claim3 := by
  unfold claim3
  intro z0 z1 z2 z3
  apply sub_nonneg.mp
  rw [show ((191/760 : ℝ) * z0 * z0 + (-23/76 : ℝ) * z0 * z1 + (191/760 : ℝ) * z1 * z1 + (39/760 : ℝ) * z2 * z2 + (39/380 : ℝ) * z2 * z3 + (39/760 : ℝ) * z3 * z3) - ((0 : ℝ)) = (191/760 : ℝ) * ((1 : ℝ) * z0 + (-115/191 : ℝ) * z1)^2 + (153/955 : ℝ) * ((1 : ℝ) * z1)^2 + (39/760 : ℝ) * ((1 : ℝ) * z2 + (1 : ℝ) * z3)^2 by ring]
  positivity

def claim4 : Prop :=
  (761/760 : ℝ) * (1 : ℝ) + (-39/760 : ℝ) * (1 : ℝ) = (19/20 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (761/760 : ℝ) * (761/760 : ℝ) + (-39/760 : ℝ) * (39/760 : ℝ) = (1 : ℝ) ∧
    (761/760 : ℝ) * (39/760 : ℝ) + (-39/760 : ℝ) * (761/760 : ℝ) = (0 : ℝ) ∧
    (-39/760 : ℝ) * (1 : ℝ) + (761/760 : ℝ) * (1 : ℝ) = (19/20 : ℝ) ∧
    (-39/760 : ℝ) * (761/760 : ℝ) + (761/760 : ℝ) * (39/760 : ℝ) = (0 : ℝ) ∧
    (-39/760 : ℝ) * (39/760 : ℝ) + (761/760 : ℝ) * (761/760 : ℝ) = (1 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  0 < (1 : ℝ) * (9/10 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (9/40 : ℝ) * (z0^2 + z1^2 + z2^2 + z3^2) ≤ (7/10 : ℝ) * z0 * z0 + (21/20 : ℝ) * z1 * z1 + (9/10 : ℝ) * z2 * z2 + (21/20 : ℝ) * z3 * z3

private theorem check6 : claim6 := by
  unfold claim6
  intro z0 z1 z2 z3
  apply sub_nonneg.mp
  rw [show ((7/10 : ℝ) * z0 * z0 + (21/20 : ℝ) * z1 * z1 + (9/10 : ℝ) * z2 * z2 + (21/20 : ℝ) * z3 * z3) - ((9/40 : ℝ) * (z0^2 + z1^2 + z2^2 + z3^2)) = (19/40 : ℝ) * ((1 : ℝ) * z0)^2 + (33/40 : ℝ) * ((1 : ℝ) * z1)^2 + (27/40 : ℝ) * ((1 : ℝ) * z2)^2 + (33/40 : ℝ) * ((1 : ℝ) * z3)^2 by ring]
  positivity

def claim7 : Prop :=
  (20/21 : ℝ) * (-21/20 : ℝ) * (-21/20 : ℝ) + (2 : ℝ) * (-21/20 : ℝ) * (1 : ℝ) + (20/21 : ℝ) * (1 : ℝ) * (1 : ℝ) = (-41/420 : ℝ) ∧ (-41/420 : ℝ) < 0

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 ∧ claim4 ∧ claim5 ∧ claim6 ∧ claim7 :=
  ⟨check0, check1, check2, check3, check4, check5, check6, check7⟩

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
