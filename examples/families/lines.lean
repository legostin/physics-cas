-- Conditional on the retained affine covers, instrument model and menu.
-- Each score bound quantifies over the full cell, including old readouts.
-- The cost bound uses necessary clauses from the displayed common outcomes.
import PhysicsCAS

namespace Generated
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

-- Separation with future tolerances multiplied by 1
-- Score in early, late
-- flat cell 0
def claim0 : Prop :=
  ∀ x0 y0 y1 : ℝ,
    (-3 : ℝ) ≤ x0 →
    x0 ≤ (3 : ℝ) →
    y0 - (1/8 : ℝ) ≤ (0 : ℝ) + (1 : ℝ) * x0 →
    (0 : ℝ) + (1 : ℝ) * x0 ≤ y0 + (1/8 : ℝ) →
    y1 - (1/8 : ℝ) ≤ (0 : ℝ) + (1 : ℝ) * x0 →
    (0 : ℝ) + (1 : ℝ) * x0 ≤ y1 + (1/8 : ℝ) →
    (-1/4 : ℝ) ≤ (1 : ℝ) * y0 + (-1 : ℝ) * y1
private theorem check0 : claim0 := by
  unfold claim0
  intros
  linarith

-- rising cell 0
def claim1 : Prop :=
  ∀ x0 y0 y1 : ℝ,
    (-3 : ℝ) ≤ x0 →
    x0 ≤ (3 : ℝ) →
    y0 - (1/8 : ℝ) ≤ (0 : ℝ) + (1 : ℝ) * x0 →
    (0 : ℝ) + (1 : ℝ) * x0 ≤ y0 + (1/8 : ℝ) →
    y1 - (1/8 : ℝ) ≤ (1 : ℝ) + (1 : ℝ) * x0 →
    (1 : ℝ) + (1 : ℝ) * x0 ≤ y1 + (1/8 : ℝ) →
    (1 : ℝ) * y0 + (-1 : ℝ) * y1 ≤ (-3/4 : ℝ)
private theorem check1 : claim1 := by
  unfold claim1
  intros
  linarith

def claim2 : Prop :=
  (-3/4 : ℝ) < (-1/4 : ℝ)
private theorem check2 : claim2 := by
  unfold claim2
  norm_num

-- Common outcomes at nominal tolerance
-- Common outcome for early
-- Requires one of far, late
-- flat cell 0
def claim3 : Prop :=
  (-3 : ℝ) ≤ (-3 : ℝ) ∧
    (-3 : ℝ) ≤ (3 : ℝ) ∧
    (0 : ℝ) + (1 : ℝ) * (-3 : ℝ) + (0 : ℝ) ≤ (-3 : ℝ) + (1/8 : ℝ) ∧
    (-3 : ℝ) - (1/8 : ℝ) ≤ (0 : ℝ) + (1 : ℝ) * (-3 : ℝ) - (0 : ℝ)
private theorem check3 : claim3 := by
  unfold claim3
  norm_num

-- rising cell 0
def claim4 : Prop :=
  (-3 : ℝ) ≤ (-3 : ℝ) ∧
    (-3 : ℝ) ≤ (3 : ℝ) ∧
    (0 : ℝ) + (1 : ℝ) * (-3 : ℝ) + (0 : ℝ) ≤ (-3 : ℝ) + (1/8 : ℝ) ∧
    (-3 : ℝ) - (1/8 : ℝ) ≤ (0 : ℝ) + (1 : ℝ) * (-3 : ℝ) - (0 : ℝ)
private theorem check4 : claim4 := by
  unfold claim4
  norm_num

-- Common outcome for late
-- Requires one of early, far
-- flat cell 0
def claim5 : Prop :=
  (-3 : ℝ) ≤ (-2 : ℝ) ∧
    (-2 : ℝ) ≤ (3 : ℝ) ∧
    (0 : ℝ) + (1 : ℝ) * (-2 : ℝ) + (0 : ℝ) ≤ (-2 : ℝ) + (1/8 : ℝ) ∧
    (-2 : ℝ) - (1/8 : ℝ) ≤ (0 : ℝ) + (1 : ℝ) * (-2 : ℝ) - (0 : ℝ)
private theorem check5 : claim5 := by
  unfold claim5
  norm_num

-- rising cell 0
def claim6 : Prop :=
  (-3 : ℝ) ≤ (-3 : ℝ) ∧
    (-3 : ℝ) ≤ (3 : ℝ) ∧
    (1 : ℝ) + (1 : ℝ) * (-3 : ℝ) + (0 : ℝ) ≤ (-2 : ℝ) + (1/8 : ℝ) ∧
    (-2 : ℝ) - (1/8 : ℝ) ≤ (1 : ℝ) + (1 : ℝ) * (-3 : ℝ) - (0 : ℝ)
private theorem check6 : claim6 := by
  unfold claim6
  norm_num

-- Counts in menu order early, far, late
def claim7 : Prop :=
  ∀ p0 p1 p2 : ℕ,
    1 ≤ p1 + p2 →
    1 ≤ p0 + p1 →
    2 ≤ 1 * p0 + 4 * p1 + 1 * p2
private theorem check7 : claim7 := by
  unfold claim7
  intros
  omega

def claim8 : Prop :=
  1 + 1 = (2 : ℕ)
private theorem check8 : claim8 := by
  unfold claim8
  norm_num

theorem measurements : claim0 ∧ claim1 ∧ claim2 ∧ claim3 ∧ claim4 ∧ claim5 ∧ claim6 ∧ claim7 ∧ claim8 :=
  ⟨check0, check1, check2, check3, check4, check5, check6, check7, check8⟩

end Generated
#print axioms Generated.measurements
