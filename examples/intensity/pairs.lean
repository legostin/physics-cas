-- Polynomial equalities after kinematic reduction. Grid conversion and search are external.
import PhysicsCAS.Intensity

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 z3 B : ℝ, (((-121/6 : ℝ) + (0 : ℝ))^2 + ((-1/6 : ℝ) + (-4 : ℝ) * z0 + (4 : ℝ) * z1 + (-4 : ℝ) * z2 + (-2 : ℝ) * z3)^2 + B) - (((-3481/30 : ℝ) + (0 : ℝ))^2 + ((-1/30 : ℝ) + (-4 : ℝ) * z0 + (4 : ℝ) * z1 + (-4 : ℝ) * z2 + (-2 : ℝ) * z3)^2 + B) = (-979276/75 : ℝ) + (16/15 : ℝ) * z0 + (-16/15 : ℝ) * z1 + (16/15 : ℝ) * z2 + (8/15 : ℝ) * z3

private theorem check0 : claim0 := by
  unfold claim0
  intros; ring

def claim1 : Prop :=
  ∀ z0 z1 z2 z3 B : ℝ, (((-2/3 : ℝ) + (0 : ℝ))^2 + ((-50/3 : ℝ) + (-4 : ℝ) * z0 + (4 : ℝ) * z1 + (-4 : ℝ) * z2 + (-20 : ℝ) * z3)^2 + B) - (((-250/3 : ℝ) + (0 : ℝ))^2 + ((-10/3 : ℝ) + (-4 : ℝ) * z0 + (4 : ℝ) * z1 + (-4 : ℝ) * z2 + (-20 : ℝ) * z3)^2 + B) = (-20032/3 : ℝ) + (320/3 : ℝ) * z0 + (-320/3 : ℝ) * z1 + (320/3 : ℝ) * z2 + (1600/3 : ℝ) * z3

private theorem check1 : claim1 := by
  unfold claim1
  intros; ring

def claim2 : Prop :=
  ∀ z0 z1 z2 z3 B : ℝ, (((-121/6 : ℝ) + (0 : ℝ))^2 + ((-1/6 : ℝ) + (-4 : ℝ) * z0 + (4 : ℝ) * z1 + (-4 : ℝ) * z2 + (-2 : ℝ) * z3)^2 + B) - (((-1521/20 : ℝ) + (0 : ℝ))^2 + ((-1/20 : ℝ) + (-4 : ℝ) * z0 + (4 : ℝ) * z1 + (-4 : ℝ) * z2 + (-2 : ℝ) * z3)^2 + B) = (-9678389/1800 : ℝ) + (14/15 : ℝ) * z0 + (-14/15 : ℝ) * z1 + (14/15 : ℝ) * z2 + (7/15 : ℝ) * z3

private theorem check2 : claim2 := by
  unfold claim2
  intros; ring

def claim3 : Prop :=
  ∀ z0 z1 z2 z3 B : ℝ, (((-2/3 : ℝ) + (0 : ℝ))^2 + ((-50/3 : ℝ) + (-4 : ℝ) * z0 + (4 : ℝ) * z1 + (-4 : ℝ) * z2 + (-20 : ℝ) * z3)^2 + B) - (((-45 : ℝ) + (0 : ℝ))^2 + ((-5 : ℝ) + (-4 : ℝ) * z0 + (4 : ℝ) * z1 + (-4 : ℝ) * z2 + (-20 : ℝ) * z3)^2 + B) = (-15946/9 : ℝ) + (280/3 : ℝ) * z0 + (-280/3 : ℝ) * z1 + (280/3 : ℝ) * z2 + (1400/3 : ℝ) * z3

private theorem check3 : claim3 := by
  unfold claim3
  intros; ring

def claim4 : Prop :=
  ∀ z0 z1 z2 z3 B : ℝ, (((-121/6 : ℝ) + (0 : ℝ))^2 + ((-1/6 : ℝ) + (-4 : ℝ) * z0 + (4 : ℝ) * z1 + (-4 : ℝ) * z2 + (-2 : ℝ) * z3)^2 + B) - (((-529/12 : ℝ) + (0 : ℝ))^2 + ((-1/12 : ℝ) + (-4 : ℝ) * z0 + (4 : ℝ) * z1 + (-4 : ℝ) * z2 + (-2 : ℝ) * z3)^2 + B) = (-12293/8 : ℝ) + (2/3 : ℝ) * z0 + (-2/3 : ℝ) * z1 + (2/3 : ℝ) * z2 + (1/3 : ℝ) * z3

private theorem check4 : claim4 := by
  unfold claim4
  intros; ring

def claim5 : Prop :=
  ∀ z0 z1 z2 z3 B : ℝ, (((-2/3 : ℝ) + (0 : ℝ))^2 + ((-50/3 : ℝ) + (-4 : ℝ) * z0 + (4 : ℝ) * z1 + (-4 : ℝ) * z2 + (-20 : ℝ) * z3)^2 + B) - (((-49/3 : ℝ) + (0 : ℝ))^2 + ((-25/3 : ℝ) + (-4 : ℝ) * z0 + (4 : ℝ) * z1 + (-4 : ℝ) * z2 + (-20 : ℝ) * z3)^2 + B) = (-58 : ℝ) + (200/3 : ℝ) * z0 + (-200/3 : ℝ) * z1 + (200/3 : ℝ) * z2 + (1000/3 : ℝ) * z3

private theorem check5 : claim5 := by
  unfold claim5
  intros; ring

def claim6 : Prop :=
  ∀ z0 z1 z2 z3 B : ℝ, (((-2283121/756 : ℝ) + (0 : ℝ))^2 + ((-1/756 : ℝ) + (-4 : ℝ) * z0 + (4 : ℝ) * z1 + (-4 : ℝ) * z2 + (-2 : ℝ) * z3)^2 + B) - (((-2634129/812 : ℝ) + (0 : ℝ))^2 + ((-1/812 : ℝ) + (-4 : ℝ) * z0 + (4 : ℝ) * z1 + (-4 : ℝ) * z2 + (-2 : ℝ) * z3)^2 + B) = (-6021730732858/4291623 : ℝ) + (4/5481 : ℝ) * z0 + (-4/5481 : ℝ) * z1 + (4/5481 : ℝ) * z2 + (2/5481 : ℝ) * z3

private theorem check6 : claim6 := by
  unfold claim6
  intros; ring

def claim7 : Prop :=
  ∀ z0 z1 z2 z3 B : ℝ, (((-564001/189 : ℝ) + (0 : ℝ))^2 + ((-25/189 : ℝ) + (-4 : ℝ) * z0 + (4 : ℝ) * z1 + (-4 : ℝ) * z2 + (-20 : ℝ) * z3)^2 + B) - (((-651249/203 : ℝ) + (0 : ℝ))^2 + ((-25/203 : ℝ) + (-4 : ℝ) * z0 + (4 : ℝ) * z1 + (-4 : ℝ) * z2 + (-20 : ℝ) * z3)^2 + B) = (-5952518545984/4291623 : ℝ) + (400/5481 : ℝ) * z0 + (-400/5481 : ℝ) * z1 + (400/5481 : ℝ) * z2 + (2000/5481 : ℝ) * z3

private theorem check7 : claim7 := by
  unfold claim7
  intros; ring

theorem constraints : (((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ claim7))) :=
  ⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, check7⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Intensity.midpoint
#print axioms Intensity.contrast
#print axioms Intensity.unique
