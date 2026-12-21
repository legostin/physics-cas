-- Conditional on the retained affine covers, instrument model and menu.
-- Each score bound quantifies over the full cell, including old readouts.
-- The cost bound uses necessary clauses from the displayed common outcomes.
import PhysicsCAS

namespace Generated
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

-- Separation with future tolerances multiplied by 1
-- Score in finish
-- arch cell 0
def claim0 : Prop :=
  ∀ y0 : ℝ,
    (1 : ℝ) - (1/8 : ℝ) ≤ (1 : ℝ) →
    (1 : ℝ) ≤ (1 : ℝ) + (1/8 : ℝ) →
    y0 - (1/8 : ℝ) ≤ (0 : ℝ) →
    (0 : ℝ) ≤ y0 + (1/8 : ℝ) →
    (-1/8 : ℝ) ≤ (-1 : ℝ) * y0
private theorem check0 : claim0 := by
  unfold claim0
  intros
  linarith

-- ray cell 4
def claim1 : Prop :=
  ∀ x0 y0 : ℝ,
    (467/512 : ℝ) ≤ x0 →
    x0 ≤ (979/1024 : ℝ) →
    (1 : ℝ) - (526313/4194304 : ℝ) ≤ (-3659569/4194304 : ℝ) + (1913/1024 : ℝ) * x0 →
    (-3659569/4194304 : ℝ) + (1913/1024 : ℝ) * x0 ≤ (1 : ℝ) + (526313/4194304 : ℝ) →
    y0 - (1/8 : ℝ) ≤ (0 : ℝ) + (2 : ℝ) * x0 →
    (0 : ℝ) + (2 : ℝ) * x0 ≤ y0 + (1/8 : ℝ) →
    (-1 : ℝ) * y0 ≤ (-854729/489728 : ℝ)
private theorem check1 : claim1 := by
  unfold claim1
  intros
  linarith

-- ray cell 5
def claim2 : Prop :=
  ∀ x0 y0 : ℝ,
    (979/1024 : ℝ) ≤ x0 →
    x0 ≤ (1 : ℝ) →
    (1 : ℝ) - (526313/4194304 : ℝ) ≤ (-4012009/4194304 : ℝ) + (2003/1024 : ℝ) * x0 →
    (-4012009/4194304 : ℝ) + (2003/1024 : ℝ) * x0 ≤ (1 : ℝ) + (526313/4194304 : ℝ) →
    y0 - (1/8 : ℝ) ≤ (0 : ℝ) + (2 : ℝ) * x0 →
    (0 : ℝ) + (2 : ℝ) * x0 ≤ y0 + (1/8 : ℝ) →
    (-1 : ℝ) * y0 ≤ (-854729/489728 : ℝ)
private theorem check2 : claim2 := by
  unfold claim2
  intros
  linarith

-- ray cell 6
def claim3 : Prop :=
  ∀ x0 y0 : ℝ,
    (1 : ℝ) ≤ x0 →
    x0 ≤ (1087/1024 : ℝ) →
    (1 : ℝ) - (528257/4194304 : ℝ) ≤ (-4456321/4194304 : ℝ) + (2111/1024 : ℝ) * x0 →
    (-4456321/4194304 : ℝ) + (2111/1024 : ℝ) * x0 ≤ (1 : ℝ) + (528257/4194304 : ℝ) →
    y0 - (1/8 : ℝ) ≤ (0 : ℝ) + (2 : ℝ) * x0 →
    (0 : ℝ) + (2 : ℝ) * x0 ≤ y0 + (1/8 : ℝ) →
    (-1 : ℝ) * y0 ≤ (-854729/489728 : ℝ)
private theorem check3 : claim3 := by
  unfold claim3
  intros
  linarith

-- ray cell 7
def claim4 : Prop :=
  ∀ x0 y0 : ℝ,
    (1087/1024 : ℝ) ≤ x0 →
    x0 ≤ (575/512 : ℝ) →
    (1 : ℝ) - (528257/4194304 : ℝ) ≤ (-5004169/4194304 : ℝ) + (2237/1024 : ℝ) * x0 →
    (-5004169/4194304 : ℝ) + (2237/1024 : ℝ) * x0 ≤ (1 : ℝ) + (528257/4194304 : ℝ) →
    y0 - (1/8 : ℝ) ≤ (0 : ℝ) + (2 : ℝ) * x0 →
    (0 : ℝ) + (2 : ℝ) * x0 ≤ y0 + (1/8 : ℝ) →
    (-1 : ℝ) * y0 ≤ (-854729/489728 : ℝ)
private theorem check4 : claim4 := by
  unfold claim4
  intros
  linarith

def claim5 : Prop :=
  (-854729/489728 : ℝ) < (-1/8 : ℝ)
private theorem check5 : claim5 := by
  unfold claim5
  norm_num

-- Score in finish
-- arch cell 0
def claim6 : Prop :=
  ∀ y0 : ℝ,
    (1 : ℝ) - (1/8 : ℝ) ≤ (1 : ℝ) →
    (1 : ℝ) ≤ (1 : ℝ) + (1/8 : ℝ) →
    y0 - (1/8 : ℝ) ≤ (0 : ℝ) →
    (0 : ℝ) ≤ y0 + (1/8 : ℝ) →
    (-1/8 : ℝ) ≤ (1 : ℝ) * y0
private theorem check6 : claim6 := by
  unfold claim6
  intros
  linarith

-- ray cell 0
def claim7 : Prop :=
  ∀ x0 y0 : ℝ,
    (-575/512 : ℝ) ≤ x0 →
    x0 ≤ (-1087/1024 : ℝ) →
    (1 : ℝ) - (528257/4194304 : ℝ) ≤ (-5004169/4194304 : ℝ) + (-2237/1024 : ℝ) * x0 →
    (-5004169/4194304 : ℝ) + (-2237/1024 : ℝ) * x0 ≤ (1 : ℝ) + (528257/4194304 : ℝ) →
    y0 - (1/8 : ℝ) ≤ (0 : ℝ) + (2 : ℝ) * x0 →
    (0 : ℝ) + (2 : ℝ) * x0 ≤ y0 + (1/8 : ℝ) →
    (1 : ℝ) * y0 ≤ (-854729/489728 : ℝ)
private theorem check7 : claim7 := by
  unfold claim7
  intros
  linarith

-- ray cell 1
def claim8 : Prop :=
  ∀ x0 y0 : ℝ,
    (-1087/1024 : ℝ) ≤ x0 →
    x0 ≤ (-1 : ℝ) →
    (1 : ℝ) - (528257/4194304 : ℝ) ≤ (-4456321/4194304 : ℝ) + (-2111/1024 : ℝ) * x0 →
    (-4456321/4194304 : ℝ) + (-2111/1024 : ℝ) * x0 ≤ (1 : ℝ) + (528257/4194304 : ℝ) →
    y0 - (1/8 : ℝ) ≤ (0 : ℝ) + (2 : ℝ) * x0 →
    (0 : ℝ) + (2 : ℝ) * x0 ≤ y0 + (1/8 : ℝ) →
    (1 : ℝ) * y0 ≤ (-854729/489728 : ℝ)
private theorem check8 : claim8 := by
  unfold claim8
  intros
  linarith

-- ray cell 2
def claim9 : Prop :=
  ∀ x0 y0 : ℝ,
    (-1 : ℝ) ≤ x0 →
    x0 ≤ (-979/1024 : ℝ) →
    (1 : ℝ) - (526313/4194304 : ℝ) ≤ (-4012009/4194304 : ℝ) + (-2003/1024 : ℝ) * x0 →
    (-4012009/4194304 : ℝ) + (-2003/1024 : ℝ) * x0 ≤ (1 : ℝ) + (526313/4194304 : ℝ) →
    y0 - (1/8 : ℝ) ≤ (0 : ℝ) + (2 : ℝ) * x0 →
    (0 : ℝ) + (2 : ℝ) * x0 ≤ y0 + (1/8 : ℝ) →
    (1 : ℝ) * y0 ≤ (-854729/489728 : ℝ)
private theorem check9 : claim9 := by
  unfold claim9
  intros
  linarith

-- ray cell 3
def claim10 : Prop :=
  ∀ x0 y0 : ℝ,
    (-979/1024 : ℝ) ≤ x0 →
    x0 ≤ (-467/512 : ℝ) →
    (1 : ℝ) - (526313/4194304 : ℝ) ≤ (-3659569/4194304 : ℝ) + (-1913/1024 : ℝ) * x0 →
    (-3659569/4194304 : ℝ) + (-1913/1024 : ℝ) * x0 ≤ (1 : ℝ) + (526313/4194304 : ℝ) →
    y0 - (1/8 : ℝ) ≤ (0 : ℝ) + (2 : ℝ) * x0 →
    (0 : ℝ) + (2 : ℝ) * x0 ≤ y0 + (1/8 : ℝ) →
    (1 : ℝ) * y0 ≤ (-854729/489728 : ℝ)
private theorem check10 : claim10 := by
  unfold claim10
  intros
  linarith

def claim11 : Prop :=
  (-854729/489728 : ℝ) < (-1/8 : ℝ)
private theorem check11 : claim11 := by
  unfold claim11
  norm_num

-- Common outcomes at nominal tolerance
-- Common outcome for ∅
-- Requires one of finish
-- arch cell 0
def claim12 : Prop :=
  (1 : ℝ) + (0 : ℝ) ≤ (1 : ℝ) + (1/8 : ℝ) ∧
    (1 : ℝ) - (1/8 : ℝ) ≤ (1 : ℝ) - (0 : ℝ)
private theorem check12 : claim12 := by
  unfold claim12
  norm_num

-- ray cell 1
def claim13 : Prop :=
  (-1087/1024 : ℝ) ≤ (-2239/2111 : ℝ) ∧
    (-2239/2111 : ℝ) ≤ (-1 : ℝ) ∧
    (-4456321/4194304 : ℝ) + (-2111/1024 : ℝ) * (-2239/2111 : ℝ) + (3969/4194304 : ℝ) ≤ (1 : ℝ) + (1/8 : ℝ) ∧
    (1 : ℝ) - (1/8 : ℝ) ≤ (-4456321/4194304 : ℝ) + (-2111/1024 : ℝ) * (-2239/2111 : ℝ) - (3969/4194304 : ℝ)
private theorem check13 : claim13 := by
  unfold claim13
  norm_num

-- Counts in menu order finish
def claim14 : Prop :=
  ∀ p0 : ℕ,
    1 ≤ p0 →
    1 ≤ 1 * p0
private theorem check14 : claim14 := by
  unfold claim14
  intros
  omega

def claim15 : Prop :=
  1 = (1 : ℕ)
private theorem check15 : claim15 := by
  unfold claim15
  norm_num

theorem measurements : claim0 ∧ claim1 ∧ claim2 ∧ claim3 ∧ claim4 ∧ claim5 ∧ claim6 ∧ claim7 ∧ claim8 ∧ claim9 ∧ claim10 ∧ claim11 ∧ claim12 ∧ claim13 ∧ claim14 ∧ claim15 :=
  ⟨check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14, check15⟩

end Generated
#print axioms Generated.measurements
