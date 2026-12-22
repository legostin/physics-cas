-- Static action samples and compiled interval inequalities.
-- Translation from the physical model to these coefficients is external.
import PhysicsCAS.Structure

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

noncomputable def kernel0_0 (z : ℝ) : ℝ := ((1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) / (z + (0 : ℝ))) + ((1 : ℝ) * (1/3 : ℝ) * (1 : ℝ) * (1 : ℝ) / (z + (1 : ℝ))) + ((-1 : ℝ) * (4/3 : ℝ) * (1 : ℝ) * (1 : ℝ) / (z + (4 : ℝ)))

def claim0 : Prop :=
  kernel0_0 (1 : ℝ) = (9/10 : ℝ) ∧
  kernel0_0 (2 : ℝ) = (7/18 : ℝ) ∧
  kernel0_0 (3 : ℝ) = (19/84 : ℝ) ∧
  kernel0_0 (4 : ℝ) = (3/20 : ℝ) ∧
  kernel0_0 (5 : ℝ) = (29/270 : ℝ) ∧
  kernel0_0 (6 : ℝ) = (17/210 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num [kernel0_0]

noncomputable def kernel0_1 (z : ℝ) : ℝ := 0

def claim1 : Prop :=
  kernel0_1 (1 : ℝ) = (0 : ℝ) ∧
  kernel0_1 (2 : ℝ) = (0 : ℝ) ∧
  kernel0_1 (3 : ℝ) = (0 : ℝ) ∧
  kernel0_1 (4 : ℝ) = (0 : ℝ) ∧
  kernel0_1 (5 : ℝ) = (0 : ℝ) ∧
  kernel0_1 (6 : ℝ) = (0 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num [kernel0_1]

noncomputable def kernel1_1 (z : ℝ) : ℝ := ((-1 : ℝ) * (1 : ℝ) * (1 : ℝ) * (1 : ℝ) / (z + (0 : ℝ)))

def claim2 : Prop :=
  kernel1_1 (1 : ℝ) = (-1 : ℝ) ∧
  kernel1_1 (2 : ℝ) = (-1/2 : ℝ) ∧
  kernel1_1 (3 : ℝ) = (-1/3 : ℝ) ∧
  kernel1_1 (4 : ℝ) = (-1/4 : ℝ) ∧
  kernel1_1 (5 : ℝ) = (-1/5 : ℝ) ∧
  kernel1_1 (6 : ℝ) = (-1/6 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num [kernel1_1]

def claim3 : Prop :=
  ∀ t : ℝ,
    (1/120 : ℝ) * (t + (2 : ℝ)) * (t + (3 : ℝ)) * (t + (4 : ℝ)) * (t + (5 : ℝ)) * (t + (6 : ℝ)) +
    (-1/24 : ℝ) * (t + (1 : ℝ)) * (t + (3 : ℝ)) * (t + (4 : ℝ)) * (t + (5 : ℝ)) * (t + (6 : ℝ)) +
    (1/12 : ℝ) * (t + (1 : ℝ)) * (t + (2 : ℝ)) * (t + (4 : ℝ)) * (t + (5 : ℝ)) * (t + (6 : ℝ)) +
    (-1/12 : ℝ) * (t + (1 : ℝ)) * (t + (2 : ℝ)) * (t + (3 : ℝ)) * (t + (5 : ℝ)) * (t + (6 : ℝ)) +
    (1/24 : ℝ) * (t + (1 : ℝ)) * (t + (2 : ℝ)) * (t + (3 : ℝ)) * (t + (4 : ℝ)) * (t + (6 : ℝ)) +
    (-1/120 : ℝ) * (t + (1 : ℝ)) * (t + (2 : ℝ)) * (t + (3 : ℝ)) * (t + (4 : ℝ)) * (t + (5 : ℝ)) = 1

private theorem check3 : claim3 := by
  unfold claim3
  intro t
  ring

def claim4 : Prop :=
  ∀ y0 y1 y2 y3 y4 y5 d0 : ℝ,
  (9/10 : ℝ) ≤ y0 →
  y0 ≤ (9/10 : ℝ) →
  (7/18 : ℝ) ≤ y1 →
  y1 ≤ (7/18 : ℝ) →
  (19/84 : ℝ) ≤ y2 →
  y2 ≤ (19/84 : ℝ) →
  (3/20 : ℝ) ≤ y3 →
  y3 ≤ (3/20 : ℝ) →
  (29/270 : ℝ) ≤ y4 →
  y4 ≤ (29/270 : ℝ) →
  (17/210 : ℝ) ≤ y5 →
  y5 ≤ (17/210 : ℝ) →
  0 ≤ d0 →
  d0 = 1 →
  (41/28350 : ℝ) ≤ d0 * ((1/120 : ℝ) * y0 + (-1/24 : ℝ) * y1 + (1/12 : ℝ) * y2 + (-1/12 : ℝ) * y3 + (1/24 : ℝ) * y4 + (-1/120 : ℝ) * y5)

private theorem check4 : claim4 := by
  unfold claim4
  intro y0 y1 y2 y3 y4 y5 d0 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 hd0 total
  have l0 : (41/28350 : ℝ) ≤ (1/120 : ℝ) * y0 + (-1/24 : ℝ) * y1 + (1/12 : ℝ) * y2 + (-1/12 : ℝ) * y3 + (1/24 : ℝ) * y4 + (-1/120 : ℝ) * y5 := by
    linear_combination (1/120 : ℝ) * a0 + (1/24 : ℝ) * b1 + (1/12 : ℝ) * a2 + (1/12 : ℝ) * b3 + (1/24 : ℝ) * a4 + (1/120 : ℝ) * b5
  have m0 := mul_le_mul_of_nonneg_left l0 hd0
  linear_combination m0 + (-41/28350 : ℝ) * total

def claim5 : Prop :=
  ∀ y0 y1 y2 y3 y4 y5 d0 : ℝ,
  (-1 : ℝ) ≤ y0 →
  y0 ≤ (-1 : ℝ) →
  (-1/2 : ℝ) ≤ y1 →
  y1 ≤ (-1/2 : ℝ) →
  (-1/3 : ℝ) ≤ y2 →
  y2 ≤ (-1/3 : ℝ) →
  (-1/4 : ℝ) ≤ y3 →
  y3 ≤ (-1/4 : ℝ) →
  (-1/5 : ℝ) ≤ y4 →
  y4 ≤ (-1/5 : ℝ) →
  (-1/6 : ℝ) ≤ y5 →
  y5 ≤ (-1/6 : ℝ) →
  0 ≤ d0 →
  d0 = 1 →
  (1/720 : ℝ) ≤ d0 * ((-1/120 : ℝ) * y0 + (1/24 : ℝ) * y1 + (-1/12 : ℝ) * y2 + (1/12 : ℝ) * y3 + (-1/24 : ℝ) * y4 + (1/120 : ℝ) * y5)

private theorem check5 : claim5 := by
  unfold claim5
  intro y0 y1 y2 y3 y4 y5 d0 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 hd0 total
  have l0 : (1/720 : ℝ) ≤ (-1/120 : ℝ) * y0 + (1/24 : ℝ) * y1 + (-1/12 : ℝ) * y2 + (1/12 : ℝ) * y3 + (-1/24 : ℝ) * y4 + (1/120 : ℝ) * y5 := by
    linear_combination (1/120 : ℝ) * b0 + (1/24 : ℝ) * a1 + (1/12 : ℝ) * b2 + (1/12 : ℝ) * a3 + (1/24 : ℝ) * b4 + (1/120 : ℝ) * a5
  have m0 := mul_le_mul_of_nonneg_left l0 hd0
  linear_combination m0 + (-1/720 : ℝ) * total

def claim6 : Prop :=
  ∀ A r m : ℝ, 0 ≤ m → (24/5 : ℝ) ≤ A / ((1 : ℝ) + m) → A / ((1 : ℝ) + m) ≤ (24/5 : ℝ) →
  (22/27 : ℝ) ≤ A*r / ((1 : ℝ) + (4 : ℝ) + m) → A*r / ((1 : ℝ) + (4 : ℝ) + m) ≤ (22/27 : ℝ) →
  (605/4374 : ℝ) ≤ A*r^2 / ((1 : ℝ) + 2*(4 : ℝ) + m) ∧ A*r^2 / ((1 : ℝ) + 2*(4 : ℝ) + m) ≤ (15125/39366 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  intro A r m hm hu hu' hv hv'
  obtain ⟨f, eq, hf, hf'⟩ := Structure.ratio (1 : ℝ) (4 : ℝ) m A r (by norm_num) (by norm_num) hm
  have hb := Structure.enclose (by norm_num) hu hu' (by norm_num) hv hv' hf hf' eq
  norm_num at hb ⊢
  exact hb

def claim7 : Prop :=
  ∀ A r m : ℝ, 0 ≤ m → (61/42 : ℝ) ≤ A / ((3 : ℝ) + m) → A / ((3 : ℝ) + m) ≤ (61/42 : ℝ) →
  (139/210 : ℝ) ≤ A*r / ((3 : ℝ) + (3 : ℝ) + m) → A*r / ((3 : ℝ) + (3 : ℝ) + m) ≤ (139/210 : ℝ) →
  (19321/64050 : ℝ) ≤ A*r^2 / ((3 : ℝ) + 2*(3 : ℝ) + m) ∧ A*r^2 / ((3 : ℝ) + 2*(3 : ℝ) + m) ≤ (38642/96075 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  intro A r m hm hu hu' hv hv'
  obtain ⟨f, eq, hf, hf'⟩ := Structure.ratio (3 : ℝ) (3 : ℝ) m A r (by norm_num) (by norm_num) hm
  have hb := Structure.enclose (by norm_num) hu hu' (by norm_num) hv hv' hf hf' eq
  norm_num at hb ⊢
  exact hb

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 ∧ claim4 ∧ claim5 ∧ claim6 ∧ claim7 :=
  ⟨check0, check1, check2, check3, check4, check5, check6, check7⟩

end Generated
#print axioms Generated.constraints
