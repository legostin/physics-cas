-- Compiled equalities and speed witnesses. The construction of the pencil is external.
import PhysicsCAS.Atlas

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  0 < (1 : ℝ) * (9/10 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (21/100 : ℝ) * (z0^2 + z1^2 + z2^2 + z3^2) ≤ (7/10 : ℝ) * z0 * z0 + (9/10 : ℝ) * z1 * z1 + (9/10 : ℝ) * z2 * z2 + (9/10 : ℝ) * z3 * z3

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 z2 z3
  apply sub_nonneg.mp
  rw [show ((7/10 : ℝ) * z0 * z0 + (9/10 : ℝ) * z1 * z1 + (9/10 : ℝ) * z2 * z2 + (9/10 : ℝ) * z3 * z3) - ((21/100 : ℝ) * (z0^2 + z1^2 + z2^2 + z3^2)) = (49/100 : ℝ) * ((1 : ℝ) * z0)^2 + (69/100 : ℝ) * ((1 : ℝ) * z1)^2 + (69/100 : ℝ) * ((1 : ℝ) * z2)^2 + (69/100 : ℝ) * ((1 : ℝ) * z3)^2 by ring]
  positivity

def claim2 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (45/181 : ℝ) * (z0^2 + z1^2 + z2^2 + z3^2) ≤ (9/10 : ℝ) * z0 * z0 + (10/9 : ℝ) * z1 * z1 + (10/9 : ℝ) * z2 * z2 + (9/10 : ℝ) * z3 * z3

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 z1 z2 z3
  apply sub_nonneg.mp
  rw [show ((9/10 : ℝ) * z0 * z0 + (10/9 : ℝ) * z1 * z1 + (10/9 : ℝ) * z2 * z2 + (9/10 : ℝ) * z3 * z3) - ((45/181 : ℝ) * (z0^2 + z1^2 + z2^2 + z3^2)) = (1179/1810 : ℝ) * ((1 : ℝ) * z0)^2 + (1405/1629 : ℝ) * ((1 : ℝ) * z1)^2 + (1405/1629 : ℝ) * ((1 : ℝ) * z2)^2 + (1179/1810 : ℝ) * ((1 : ℝ) * z3)^2 by ring]
  positivity

def claim3 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (0 : ℝ) ≤ (1/5 : ℝ) * z0 * z0 + (19/90 : ℝ) * z1 * z1 + (19/90 : ℝ) * z2 * z2

private theorem check3 : claim3 := by
  unfold claim3
  intro z0 z1 z2 z3
  apply sub_nonneg.mp
  rw [show ((1/5 : ℝ) * z0 * z0 + (19/90 : ℝ) * z1 * z1 + (19/90 : ℝ) * z2 * z2) - ((0 : ℝ)) = (1/5 : ℝ) * ((1 : ℝ) * z0)^2 + (19/90 : ℝ) * ((1 : ℝ) * z1)^2 + (19/90 : ℝ) * ((1 : ℝ) * z2)^2 by ring]
  positivity

def claim4 : Prop :=
  (9/10 : ℝ) * (1 : ℝ) = (9/10 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (9/10 : ℝ) * (10/9 : ℝ) = (1 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (10/9 : ℝ) * (9/10 : ℝ) = (1 : ℝ) ∧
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
  ∀ z0 z1 z2 z3 : ℝ, (21/100 : ℝ) * (z0^2 + z1^2 + z2^2 + z3^2) ≤ (7/10 : ℝ) * z0 * z0 + (9/10 : ℝ) * z1 * z1 + (9/10 : ℝ) * z2 * z2 + (9/10 : ℝ) * z3 * z3

private theorem check6 : claim6 := by
  unfold claim6
  intro z0 z1 z2 z3
  apply sub_nonneg.mp
  rw [show ((7/10 : ℝ) * z0 * z0 + (9/10 : ℝ) * z1 * z1 + (9/10 : ℝ) * z2 * z2 + (9/10 : ℝ) * z3 * z3) - ((21/100 : ℝ) * (z0^2 + z1^2 + z2^2 + z3^2)) = (49/100 : ℝ) * ((1 : ℝ) * z0)^2 + (69/100 : ℝ) * ((1 : ℝ) * z1)^2 + (69/100 : ℝ) * ((1 : ℝ) * z2)^2 + (69/100 : ℝ) * ((1 : ℝ) * z3)^2 by ring]
  positivity

def claim7 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (90/361 : ℝ) * (z0^2 + z1^2 + z2^2 + z3^2) ≤ (9/10 : ℝ) * z0 * z0 + (1 : ℝ) * z1 * z1 + (10/9 : ℝ) * z2 * z2 + (1 : ℝ) * z3 * z3

private theorem check7 : claim7 := by
  unfold claim7
  intro z0 z1 z2 z3
  apply sub_nonneg.mp
  rw [show ((9/10 : ℝ) * z0 * z0 + (1 : ℝ) * z1 * z1 + (10/9 : ℝ) * z2 * z2 + (1 : ℝ) * z3 * z3) - ((90/361 : ℝ) * (z0^2 + z1^2 + z2^2 + z3^2)) = (2349/3610 : ℝ) * ((1 : ℝ) * z0)^2 + (271/361 : ℝ) * ((1 : ℝ) * z1)^2 + (2800/3249 : ℝ) * ((1 : ℝ) * z2)^2 + (271/361 : ℝ) * ((1 : ℝ) * z3)^2 by ring]
  positivity

def claim8 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (0 : ℝ) ≤ (11/100 : ℝ) * z0 * z0 + (1/10 : ℝ) * z2 * z2

private theorem check8 : claim8 := by
  unfold claim8
  intro z0 z1 z2 z3
  apply sub_nonneg.mp
  rw [show ((11/100 : ℝ) * z0 * z0 + (1/10 : ℝ) * z2 * z2) - ((0 : ℝ)) = (11/100 : ℝ) * ((1 : ℝ) * z0)^2 + (1/10 : ℝ) * ((1 : ℝ) * z2)^2 by ring]
  positivity

def claim9 : Prop :=
  (9/10 : ℝ) * (1 : ℝ) = (9/10 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (9/10 : ℝ) * (10/9 : ℝ) = (1 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (1 : ℝ) * (1 : ℝ) = (1 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  0 < (1 : ℝ) * (9/10 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (21/100 : ℝ) * (z0^2 + z1^2 + z2^2 + z3^2) ≤ (7/10 : ℝ) * z0 * z0 + (9/10 : ℝ) * z1 * z1 + (9/10 : ℝ) * z2 * z2 + (9/10 : ℝ) * z3 * z3

private theorem check11 : claim11 := by
  unfold claim11
  intro z0 z1 z2 z3
  apply sub_nonneg.mp
  rw [show ((7/10 : ℝ) * z0 * z0 + (9/10 : ℝ) * z1 * z1 + (9/10 : ℝ) * z2 * z2 + (9/10 : ℝ) * z3 * z3) - ((21/100 : ℝ) * (z0^2 + z1^2 + z2^2 + z3^2)) = (49/100 : ℝ) * ((1 : ℝ) * z0)^2 + (69/100 : ℝ) * ((1 : ℝ) * z1)^2 + (69/100 : ℝ) * ((1 : ℝ) * z2)^2 + (69/100 : ℝ) * ((1 : ℝ) * z3)^2 by ring]
  positivity

def claim12 : Prop :=
  (89/90 : ℝ) * (-90/89 : ℝ) * (-90/89 : ℝ) + (2 : ℝ) * (-90/89 : ℝ) * (1 : ℝ) + (89/90 : ℝ) * (1 : ℝ) * (1 : ℝ) = (-179/8010 : ℝ) ∧ (-179/8010 : ℝ) < 0

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 ∧ claim4 ∧ claim5 ∧ claim6 ∧ claim7 ∧ claim8 ∧ claim9 ∧ claim10 ∧ claim11 ∧ claim12 :=
  ⟨check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12⟩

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
