-- Compiled extremal inequalities and attaining points for the prior and chosen plans.
-- Translation to rows and coverage of other portfolios are checked in Python.
import PhysicsCAS.Resolve

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (1 : ℝ) * z1 + (0 : ℝ) = (0 : ℝ) + (1 : ℝ) * ((1 : ℝ) * z1 + (0 : ℝ))

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 z3
  ring

def claim1 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (1 : ℝ) * z2 + (0 : ℝ) = (0 : ℝ) + (1 : ℝ) * ((1 : ℝ) * z2 + (0 : ℝ))

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 z2 z3
  ring

def claim2 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-1 : ℝ) * z2 ≤ (2/5 : ℝ) →
  (-1 : ℝ) * z2 ≤ (2/5 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 z1 z2 z3 h0
  linear_combination (1 : ℝ) * h0

def claim3 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (1 : ℝ) * z2 ≤ (12/5 : ℝ) →
  (1 : ℝ) * z2 ≤ (12/5 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro z0 z1 z2 z3 h0
  linear_combination (1 : ℝ) * h0

def claim4 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (0 : ℝ) + (0 : ℝ) = (0 : ℝ) + (1 : ℝ) * ((1 : ℝ) * z2 + (0 : ℝ)) + (-1 : ℝ) * ((1 : ℝ) * z2 + (0 : ℝ))

private theorem check4 : claim4 := by
  unfold claim4
  intro z0 z1 z2 z3
  ring

def claim5 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, (-1 : ℝ) * z6 ≤ (0 : ℝ) →
  (-1 : ℝ) * z2 + (1 : ℝ) * z6 ≤ (7/250 : ℝ) →
  (-1 : ℝ) * z2 ≤ (7/250 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  intro z0 z1 z2 z3 z4 z5 z6 z7 h0 h1
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h1

def claim6 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 : ℝ, (1 : ℝ) * z6 ≤ (0 : ℝ) →
  (1 : ℝ) * z2 + (-1 : ℝ) * z6 ≤ (7/250 : ℝ) →
  (1 : ℝ) * z2 ≤ (7/250 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  intro z0 z1 z2 z3 z4 z5 z6 z7 h0 h1
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h1

def claim7 : Prop :=
  ((-9/20 : ℝ) ≤ (-89/50 : ℝ) * (26069/35600 : ℝ) + (89/200 : ℝ) * (21/100 : ℝ) + (1 : ℝ) * (1 : ℝ) ∧ (-89/50 : ℝ) * (26069/35600 : ℝ) + (89/200 : ℝ) * (21/100 : ℝ) + (1 : ℝ) * (1 : ℝ) ≤ (3/100 : ℝ)) ∧
  ((-2/5 : ℝ) ≤ (1 : ℝ) * (1 : ℝ) ∧ (1 : ℝ) * (1 : ℝ) ≤ (12/5 : ℝ)) ∧
  ((-1/50 : ℝ) ≤ (1 : ℝ) * (21/100 : ℝ) ∧ (1 : ℝ) * (21/100 : ℝ) ≤ (11/25 : ℝ)) ∧
  (0 < (1 : ℝ))

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  ((-9/20 : ℝ) ≤ (1 : ℝ) * (-2/5 : ℝ) ∧ (1 : ℝ) * (-2/5 : ℝ) ≤ (3/100 : ℝ)) ∧
  ((-2/5 : ℝ) ≤ (1 : ℝ) * (-2/5 : ℝ) ∧ (1 : ℝ) * (-2/5 : ℝ) ≤ (12/5 : ℝ)) ∧
  ((-1/50 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (11/25 : ℝ)) ∧
  ((-1 : ℝ) * (-2/5 : ℝ) = (2/5 : ℝ))

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  ((-9/20 : ℝ) ≤ (-89/50 : ℝ) * (237/178 : ℝ) + (1 : ℝ) * (12/5 : ℝ) ∧ (-89/50 : ℝ) * (237/178 : ℝ) + (1 : ℝ) * (12/5 : ℝ) ≤ (3/100 : ℝ)) ∧
  ((-2/5 : ℝ) ≤ (1 : ℝ) * (12/5 : ℝ) ∧ (1 : ℝ) * (12/5 : ℝ) ≤ (12/5 : ℝ)) ∧
  ((1 : ℝ) * (12/5 : ℝ) = (12/5 : ℝ)) ∧
  ((-9/20 : ℝ) ≤ (-89/50 : ℝ) * (237/1246 : ℝ) ∧ (-89/50 : ℝ) * (237/1246 : ℝ) ≤ (3/100 : ℝ))

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  ((-2/5 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (12/5 : ℝ)) ∧
  ((0 : ℝ) = (0 : ℝ)) ∧
  ((-9/20 : ℝ) ≤ (1 : ℝ) * (-7/250 : ℝ) ∧ (1 : ℝ) * (-7/250 : ℝ) ≤ (3/100 : ℝ)) ∧
  ((-2/5 : ℝ) ≤ (1 : ℝ) * (-7/250 : ℝ) ∧ (1 : ℝ) * (-7/250 : ℝ) ≤ (12/5 : ℝ))

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  ((-9/20 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (3/100 : ℝ)) ∧
  ((-7/250 : ℝ) ≤ (1 : ℝ) * (-7/250 : ℝ) ∧ (1 : ℝ) * (-7/250 : ℝ) ≤ (7/250 : ℝ)) ∧
  ((-1 : ℝ) * (-7/250 : ℝ) = (7/250 : ℝ)) ∧
  ((-9/20 : ℝ) ≤ (1 : ℝ) * (7/250 : ℝ) ∧ (1 : ℝ) * (7/250 : ℝ) ≤ (3/100 : ℝ))

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  ((-2/5 : ℝ) ≤ (1 : ℝ) * (7/250 : ℝ) ∧ (1 : ℝ) * (7/250 : ℝ) ≤ (12/5 : ℝ)) ∧
  ((-7/250 : ℝ) ≤ (1 : ℝ) * (7/250 : ℝ) ∧ (1 : ℝ) * (7/250 : ℝ) ≤ (7/250 : ℝ)) ∧
  ((1 : ℝ) * (7/250 : ℝ) = (7/250 : ℝ)) ∧
  ((-89/50 : ℝ) * (1 : ℝ) + (1 : ℝ) * (89/50 : ℝ) = 0)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  ((0 : ℝ) = 0) ∧
  ((1 : ℝ) * (1 : ℝ) = 1) ∧
  ((-9/20 : ℝ) ≤ (89/200 : ℝ) * (21/100 : ℝ) + (1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (-26069/20000 : ℝ) ∧ (89/200 : ℝ) * (21/100 : ℝ) + (1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (-26069/20000 : ℝ) ≤ (3/100 : ℝ)) ∧
  ((-89/50 : ℝ) * (1/4 : ℝ) + (1 : ℝ) * (89/200 : ℝ) = 0)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  ((4 : ℝ) * (1/4 : ℝ) = 1) ∧
  ((-9/20 : ℝ) ≤ (-89/50 : ℝ) * (21/400 : ℝ) + (89/200 : ℝ) * (21/100 : ℝ) + (1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (-121/100 : ℝ) ∧ (-89/50 : ℝ) * (21/400 : ℝ) + (89/200 : ℝ) * (21/100 : ℝ) + (1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (-121/100 : ℝ) ≤ (3/100 : ℝ)) ∧
  ((4 : ℝ) * (21/400 : ℝ) + (-1 : ℝ) * (21/100 : ℝ) = (0 : ℝ))

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

theorem constraints : (((claim0 ∧ (claim1 ∧ claim2)) ∧ ((claim3 ∧ claim4) ∧ (claim5 ∧ claim6))) ∧ (((claim7 ∧ claim8) ∧ (claim9 ∧ claim10)) ∧ ((claim11 ∧ claim12) ∧ (claim13 ∧ claim14)))) :=
  ⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨⟨check3, check4⟩, ⟨check5, check6⟩⟩⟩, ⟨⟨⟨check7, check8⟩, ⟨check9, check10⟩⟩, ⟨⟨check11, check12⟩, ⟨check13, check14⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Resolve.common
#print axioms Resolve.ratio
#print axioms Resolve.indistinguishable
#print axioms Resolve.identify
#print axioms Resolve.conformal
#print axioms Resolve.invariant
#print axioms Resolve.universal
#print axioms Resolve.lunar
