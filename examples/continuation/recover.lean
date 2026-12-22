-- The map, interval enclosure and assembly of LP rows are external.
-- Real inequalities, kernel moments and dual arithmetic are checked here.
import PhysicsCAS.Continuation

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 : ℝ, (-16666666666667/100000000000000 : ℝ) * z0 ≤ (-33333/100000 : ℝ) →
  (74999999999999/100000000000000 : ℝ) * z0 ≤ (30469/50000 : ℝ) →
  (0 : ℝ) ≤ (-1484341666666613021/9166666666666600000 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 h0 h1
  linear_combination (74999999999999/91666666666666 : ℝ) * h0 + (16666666666667/91666666666666 : ℝ) * h1

def claim1 : Prop :=
  0 < (1484341666666613021/9166666666666600000 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z0 ≤ (-1 : ℝ) →
  (20222170203923/25000000000000 : ℝ) * z0 ≤ (39669/50000 : ℝ) →
  (0 : ℝ) ≤ (-387670203923/45222170203923 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 z1 z2 h0 h1
  linear_combination (20222170203923/45222170203923 : ℝ) * h0 + (25000000000000/45222170203923 : ℝ) * h1

def claim3 : Prop :=
  0 < (387670203923/45222170203923 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  ∀ z0 z1 : ℝ, (-1 : ℝ) * z1 ≤ (0 : ℝ) →
  (-1 : ℝ) * z1 ≤ (0 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro z0 z1 h0
  linear_combination (1 : ℝ) * h0

def claim5 : Prop :=
  0 ≤ (1 : ℝ) ∧
  (1 : ℝ)*(1 : ℝ) ≤ (1 : ℝ) ∧
  (-1 : ℝ)*(1 : ℝ) ≤ (-1 : ℝ) ∧
  (16666666666667/50000000000000 : ℝ)*(1 : ℝ) ≤ (16667/50000 : ℝ) ∧
  (-33333333333333/100000000000000 : ℝ)*(1 : ℝ) ≤ (-33333/100000 : ℝ) ∧
  (60937500000001/100000000000000 : ℝ)*(1 : ℝ) ≤ (30469/50000 : ℝ) ∧
  (-60937499999999/100000000000000 : ℝ)*(1 : ℝ) ≤ (-60937/100000 : ℝ) ∧
  (39668808699951/50000000000000 : ℝ)*(1 : ℝ) ≤ (39669/50000 : ℝ) ∧
  (-79337617399901/100000000000000 : ℝ)*(1 : ℝ) ≤ (-79337/100000 : ℝ) ∧
  (0 : ℝ) ≤ 1

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

theorem constraints : ((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) :=
  ⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩

end Generated
#print axioms Generated.constraints
