-- Optimal cost over the reals or rational finite-trial arithmetic.
-- Model assembly, full enumeration and interval evaluation are external.
import PhysicsCAS.Rescale

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 48000000
set_option maxRecDepth 24000

def admissible (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ) (b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : ℕ) : Prop :=
  (-1 : ℝ) * z0 + (-1 : ℝ) * z1 + (5 : ℝ) * z2 = (0 : ℝ) ∧
  (1 : ℝ) * z6 = (3 : ℝ) ∧
  ((-2 : ℝ) * z0 + (8 : ℝ) * z2 = (0 : ℝ) ∨ 1 ≤ b2) ∧
  ((-2 : ℝ) * z0 + (5 : ℝ) * z2 + (2 : ℝ) * z5 = (0 : ℝ) ∨ 1 ≤ b3) ∧
  ((-2 : ℝ) * z1 + (5 : ℝ) * z2 + (2 : ℝ) * z6 = (0 : ℝ) ∨ 1 ≤ b4) ∧
  ((-2 : ℝ) * z0 + (-2 : ℝ) * z1 + (7 : ℝ) * z2 + (2 : ℝ) * z7 = (0 : ℝ) ∨ 1 ≤ b5) ∧
  ((3 : ℝ) * z2 = (0 : ℝ) ∨ 1 ≤ b6) ∧
  ((3 : ℝ) * z2 + (2 : ℝ) * z3 = (0 : ℝ) ∨ 1 ≤ b7) ∧
  ((3 : ℝ) * z2 + (2 : ℝ) * z4 = (0 : ℝ) ∨ 1 ≤ b8) ∧
  ((-1 : ℝ) * z0 + (4 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z5 = (0 : ℝ) ∨ 1 ≤ b9) ∧
  ((-1 : ℝ) * z1 + (4 : ℝ) * z2 + (1 : ℝ) * z4 + (1 : ℝ) * z6 = (0 : ℝ) ∨ 1 ≤ b10) ∧
  ((-1 : ℝ) * z0 + (-1 : ℝ) * z1 + (5 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4 + (1 : ℝ) * z7 = (0 : ℝ) ∨ 1 ≤ b11) ∧
  ((3 : ℝ) * z2 + (2 : ℝ) * z3 + (2 : ℝ) * z4 = (0 : ℝ) ∨ 1 ≤ b12)

def claim0 : Prop :=
  ∀ (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ) (b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : ℕ), admissible z0 z1 z2 z3 z4 z5 z6 z7 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 → 1 ≤ b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 z3 z4 z5 z6 z7 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 h
  unfold admissible at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  have cut0 : 1 ≤ b2 ∨ 1 ≤ b4 ∨ 1 ≤ b6 := by
    by_contra! bad
    have s2 := h2.resolve_right (not_le.mpr bad.1)
    have s4 := h4.resolve_right (not_le.mpr bad.2.1)
    have s6 := h6.resolve_right (not_le.mpr bad.2.2)
    have contra : (0:ℝ) = 1 := by
      linear_combination (1/3 : ℝ) * h0 + (1/3 : ℝ) * h1 + (-1/6 : ℝ) * s2 + (-1/6 : ℝ) * s4 + (1/6 : ℝ) * s6
    exact zero_ne_one contra
  have cut1 : 1 ≤ b2 ∨ 1 ≤ b6 ∨ 1 ≤ b8 ∨ 1 ≤ b10 := by
    by_contra! bad
    have s2 := h2.resolve_right (not_le.mpr bad.1)
    have s6 := h6.resolve_right (not_le.mpr bad.2.1)
    have s8 := h8.resolve_right (not_le.mpr bad.2.2.1)
    have s10 := h10.resolve_right (not_le.mpr bad.2.2.2)
    have contra : (0:ℝ) = 1 := by
      linear_combination (1/3 : ℝ) * h0 + (1/3 : ℝ) * h1 + (-1/6 : ℝ) * s2 + (1/6 : ℝ) * s6 + (1/6 : ℝ) * s8 + (-1/3 : ℝ) * s10
    exact zero_ne_one contra
  have cut2 : 1 ≤ b2 ∨ 1 ≤ b4 ∨ 1 ≤ b5 ∨ 1 ≤ b7 ∨ 1 ≤ b8 ∨ 1 ≤ b11 := by
    by_contra! bad
    have s2 := h2.resolve_right (not_le.mpr bad.1)
    have s4 := h4.resolve_right (not_le.mpr bad.2.1)
    have s5 := h5.resolve_right (not_le.mpr bad.2.2.1)
    have s7 := h7.resolve_right (not_le.mpr bad.2.2.2.1)
    have s8 := h8.resolve_right (not_le.mpr bad.2.2.2.2.1)
    have s11 := h11.resolve_right (not_le.mpr bad.2.2.2.2.2)
    have contra : (0:ℝ) = 1 := by
      linear_combination (1/3 : ℝ) * h0 + (1/3 : ℝ) * h1 + (-1/6 : ℝ) * s2 + (-1/6 : ℝ) * s4 + (1/6 : ℝ) * s5 + (1/6 : ℝ) * s7 + (1/6 : ℝ) * s8 + (-1/3 : ℝ) * s11
    exact zero_ne_one contra
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  omega

def claim1 : Prop :=
  ∃ (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ) (b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : ℕ), admissible z0 z1 z2 z3 z4 z5 z6 z7 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 ∧ b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 = 1

private theorem check1 : claim1 := by
  unfold claim1
  refine ⟨(-3 : ℝ), (3 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (-3 : ℝ), (3 : ℝ), (0 : ℝ), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ?_⟩
  norm_num [admissible]

def claim2 : Prop :=
  (-1 : ℝ)*((-3 : ℝ)) + (-1 : ℝ)*((3 : ℝ)) + (5 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (1 : ℝ)*((3 : ℝ)) = (3 : ℝ) ∧
  (-2 : ℝ)*((-3 : ℝ)) + (8 : ℝ)*((0 : ℝ)) = (6 : ℝ) ∧
  (-2 : ℝ)*((-3 : ℝ)) + (5 : ℝ)*((0 : ℝ)) + (2 : ℝ)*((-3 : ℝ)) = (0 : ℝ) ∧
  (-2 : ℝ)*((3 : ℝ)) + (5 : ℝ)*((0 : ℝ)) + (2 : ℝ)*((3 : ℝ)) = (0 : ℝ) ∧
  (-2 : ℝ)*((-3 : ℝ)) + (-2 : ℝ)*((3 : ℝ)) + (7 : ℝ)*((0 : ℝ)) + (2 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (3 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (3 : ℝ)*((0 : ℝ)) + (2 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (3 : ℝ)*((0 : ℝ)) + (2 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (-1 : ℝ)*((-3 : ℝ)) + (4 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((-3 : ℝ)) = (0 : ℝ) ∧
  (-1 : ℝ)*((3 : ℝ)) + (4 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((3 : ℝ)) = (0 : ℝ) ∧
  (-1 : ℝ)*((-3 : ℝ)) + (-1 : ℝ)*((3 : ℝ)) + (5 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (3 : ℝ)*((0 : ℝ)) + (2 : ℝ)*((0 : ℝ)) + (2 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (-1 : ℝ)*((-3 : ℝ)) + (-1 : ℝ)*((3 : ℝ)) + (-16 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (-1 : ℝ)*((-3 : ℝ)) + (-1 : ℝ)*((3 : ℝ)) + (-4 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (1 : ℝ)*((-3 : ℝ)) + (1 : ℝ)*((3 : ℝ)) + (5 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (1 : ℝ)*((-3 : ℝ)) + (1 : ℝ)*((3 : ℝ)) = (0 : ℝ) ∧
  (1 : ℝ)*((3 : ℝ)) + (1 : ℝ)*((0 : ℝ)) = (3 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

def stressed (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ) (b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : ℕ) : Prop :=
  (-1 : ℝ) * z0 + (-1 : ℝ) * z1 + (5 : ℝ) * z2 = (0 : ℝ) ∧
  (1 : ℝ) * z6 = (3 : ℝ) ∧
  ((-2 : ℝ) * z0 + (8 : ℝ) * z2 = (0 : ℝ) ∨ 2 ≤ b2) ∧
  ((-2 : ℝ) * z0 + (5 : ℝ) * z2 + (2 : ℝ) * z5 = (0 : ℝ) ∨ 1 ≤ b3) ∧
  ((-2 : ℝ) * z1 + (5 : ℝ) * z2 + (2 : ℝ) * z6 = (0 : ℝ) ∨ 1 ≤ b4) ∧
  ((-2 : ℝ) * z0 + (-2 : ℝ) * z1 + (7 : ℝ) * z2 + (2 : ℝ) * z7 = (0 : ℝ) ∨ 1 ≤ b5) ∧
  ((3 : ℝ) * z2 = (0 : ℝ) ∨ 1 ≤ b6) ∧
  ((3 : ℝ) * z2 + (2 : ℝ) * z3 = (0 : ℝ) ∨ 1 ≤ b7) ∧
  ((3 : ℝ) * z2 + (2 : ℝ) * z4 = (0 : ℝ) ∨ 1 ≤ b8) ∧
  ((-1 : ℝ) * z0 + (4 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z5 = (0 : ℝ) ∨ 1 ≤ b9) ∧
  ((-1 : ℝ) * z1 + (4 : ℝ) * z2 + (1 : ℝ) * z4 + (1 : ℝ) * z6 = (0 : ℝ) ∨ 1 ≤ b10) ∧
  ((-1 : ℝ) * z0 + (-1 : ℝ) * z1 + (5 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4 + (1 : ℝ) * z7 = (0 : ℝ) ∨ 1 ≤ b11) ∧
  ((3 : ℝ) * z2 + (2 : ℝ) * z3 + (2 : ℝ) * z4 = (0 : ℝ) ∨ 1 ≤ b12)

def claim3 : Prop :=
  ∀ (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ) (b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : ℕ), stressed z0 z1 z2 z3 z4 z5 z6 z7 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 → 2 ≤ b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12

private theorem check3 : claim3 := by
  unfold claim3
  intro z0 z1 z2 z3 z4 z5 z6 z7 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 h
  unfold stressed at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  have cut0 : 2 ≤ b2 ∨ 1 ≤ b4 ∨ 1 ≤ b6 := by
    by_contra! bad
    have s2 := h2.resolve_right (not_le.mpr bad.1)
    have s4 := h4.resolve_right (not_le.mpr bad.2.1)
    have s6 := h6.resolve_right (not_le.mpr bad.2.2)
    have contra : (0:ℝ) = 1 := by
      linear_combination (1/3 : ℝ) * h0 + (1/3 : ℝ) * h1 + (-1/6 : ℝ) * s2 + (-1/6 : ℝ) * s4 + (1/6 : ℝ) * s6
    exact zero_ne_one contra
  have cut1 : 2 ≤ b2 ∨ 1 ≤ b6 ∨ 1 ≤ b8 ∨ 1 ≤ b10 := by
    by_contra! bad
    have s2 := h2.resolve_right (not_le.mpr bad.1)
    have s6 := h6.resolve_right (not_le.mpr bad.2.1)
    have s8 := h8.resolve_right (not_le.mpr bad.2.2.1)
    have s10 := h10.resolve_right (not_le.mpr bad.2.2.2)
    have contra : (0:ℝ) = 1 := by
      linear_combination (1/3 : ℝ) * h0 + (1/3 : ℝ) * h1 + (-1/6 : ℝ) * s2 + (1/6 : ℝ) * s6 + (1/6 : ℝ) * s8 + (-1/3 : ℝ) * s10
    exact zero_ne_one contra
  have cut2 : 2 ≤ b2 ∨ 1 ≤ b5 ∨ 1 ≤ b7 ∨ 1 ≤ b8 ∨ 1 ≤ b10 ∨ 1 ≤ b11 := by
    by_contra! bad
    have s2 := h2.resolve_right (not_le.mpr bad.1)
    have s5 := h5.resolve_right (not_le.mpr bad.2.1)
    have s7 := h7.resolve_right (not_le.mpr bad.2.2.1)
    have s8 := h8.resolve_right (not_le.mpr bad.2.2.2.1)
    have s10 := h10.resolve_right (not_le.mpr bad.2.2.2.2.1)
    have s11 := h11.resolve_right (not_le.mpr bad.2.2.2.2.2)
    have contra : (0:ℝ) = 1 := by
      linear_combination (1/3 : ℝ) * h0 + (1/3 : ℝ) * h1 + (-1/6 : ℝ) * s2 + (1/6 : ℝ) * s5 + (1/6 : ℝ) * s7 + (1/3 : ℝ) * s8 + (-1/3 : ℝ) * s10 + (-1/3 : ℝ) * s11
    exact zero_ne_one contra
  have cut3 : 2 ≤ b2 ∨ 1 ≤ b7 ∨ 1 ≤ b8 ∨ 1 ≤ b10 ∨ 1 ≤ b12 := by
    by_contra! bad
    have s2 := h2.resolve_right (not_le.mpr bad.1)
    have s7 := h7.resolve_right (not_le.mpr bad.2.1)
    have s8 := h8.resolve_right (not_le.mpr bad.2.2.1)
    have s10 := h10.resolve_right (not_le.mpr bad.2.2.2.1)
    have s12 := h12.resolve_right (not_le.mpr bad.2.2.2.2)
    have contra : (0:ℝ) = 1 := by
      linear_combination (1/3 : ℝ) * h0 + (1/3 : ℝ) * h1 + (-1/6 : ℝ) * s2 + (1/6 : ℝ) * s7 + (1/3 : ℝ) * s8 + (-1/3 : ℝ) * s10 + (-1/6 : ℝ) * s12
    exact zero_ne_one contra
  have cut4 : 2 ≤ b2 ∨ 1 ≤ b3 ∨ 1 ≤ b8 ∨ 1 ≤ b9 ∨ 1 ≤ b10 ∨ 1 ≤ b12 := by
    by_contra! bad
    have s2 := h2.resolve_right (not_le.mpr bad.1)
    have s3 := h3.resolve_right (not_le.mpr bad.2.1)
    have s8 := h8.resolve_right (not_le.mpr bad.2.2.1)
    have s9 := h9.resolve_right (not_le.mpr bad.2.2.2.1)
    have s10 := h10.resolve_right (not_le.mpr bad.2.2.2.2.1)
    have s12 := h12.resolve_right (not_le.mpr bad.2.2.2.2.2)
    have contra : (0:ℝ) = 1 := by
      linear_combination (1/3 : ℝ) * h0 + (1/3 : ℝ) * h1 + (-1/6 : ℝ) * s2 + (-1/6 : ℝ) * s3 + (1/3 : ℝ) * s8 + (1/3 : ℝ) * s9 + (-1/3 : ℝ) * s10 + (-1/6 : ℝ) * s12
    exact zero_ne_one contra
  have cut5 : 2 ≤ b2 ∨ 1 ≤ b3 ∨ 1 ≤ b5 ∨ 1 ≤ b8 ∨ 1 ≤ b9 ∨ 1 ≤ b10 ∨ 1 ≤ b11 := by
    by_contra! bad
    have s2 := h2.resolve_right (not_le.mpr bad.1)
    have s3 := h3.resolve_right (not_le.mpr bad.2.1)
    have s5 := h5.resolve_right (not_le.mpr bad.2.2.1)
    have s8 := h8.resolve_right (not_le.mpr bad.2.2.2.1)
    have s9 := h9.resolve_right (not_le.mpr bad.2.2.2.2.1)
    have s10 := h10.resolve_right (not_le.mpr bad.2.2.2.2.2.1)
    have s11 := h11.resolve_right (not_le.mpr bad.2.2.2.2.2.2)
    have contra : (0:ℝ) = 1 := by
      linear_combination (1/3 : ℝ) * h0 + (1/3 : ℝ) * h1 + (-1/6 : ℝ) * s2 + (-1/6 : ℝ) * s3 + (1/6 : ℝ) * s5 + (1/3 : ℝ) * s8 + (1/3 : ℝ) * s9 + (-1/3 : ℝ) * s10 + (-1/3 : ℝ) * s11
    exact zero_ne_one contra
  have cut6 : 2 ≤ b2 ∨ 1 ≤ b5 ∨ 1 ≤ b6 ∨ 1 ≤ b7 ∨ 1 ≤ b10 ∨ 1 ≤ b11 := by
    by_contra! bad
    have s2 := h2.resolve_right (not_le.mpr bad.1)
    have s5 := h5.resolve_right (not_le.mpr bad.2.1)
    have s6 := h6.resolve_right (not_le.mpr bad.2.2.1)
    have s7 := h7.resolve_right (not_le.mpr bad.2.2.2.1)
    have s10 := h10.resolve_right (not_le.mpr bad.2.2.2.2.1)
    have s11 := h11.resolve_right (not_le.mpr bad.2.2.2.2.2)
    have contra : (0:ℝ) = 1 := by
      linear_combination (1/3 : ℝ) * h0 + (1/3 : ℝ) * h1 + (-1/6 : ℝ) * s2 + (-1/6 : ℝ) * s5 + (1/3 : ℝ) * s6 + (-1/6 : ℝ) * s7 + (-1/3 : ℝ) * s10 + (1/3 : ℝ) * s11
    exact zero_ne_one contra
  have cut7 : 2 ≤ b2 ∨ 1 ≤ b6 ∨ 1 ≤ b7 ∨ 1 ≤ b10 ∨ 1 ≤ b12 := by
    by_contra! bad
    have s2 := h2.resolve_right (not_le.mpr bad.1)
    have s6 := h6.resolve_right (not_le.mpr bad.2.1)
    have s7 := h7.resolve_right (not_le.mpr bad.2.2.1)
    have s10 := h10.resolve_right (not_le.mpr bad.2.2.2.1)
    have s12 := h12.resolve_right (not_le.mpr bad.2.2.2.2)
    have contra : (0:ℝ) = 1 := by
      linear_combination (1/3 : ℝ) * h0 + (1/3 : ℝ) * h1 + (-1/6 : ℝ) * s2 + (1/3 : ℝ) * s6 + (-1/6 : ℝ) * s7 + (-1/3 : ℝ) * s10 + (1/6 : ℝ) * s12
    exact zero_ne_one contra
  have cut8 : 2 ≤ b2 ∨ 1 ≤ b3 ∨ 1 ≤ b5 ∨ 1 ≤ b6 ∨ 1 ≤ b9 ∨ 1 ≤ b10 ∨ 1 ≤ b11 := by
    by_contra! bad
    have s2 := h2.resolve_right (not_le.mpr bad.1)
    have s3 := h3.resolve_right (not_le.mpr bad.2.1)
    have s5 := h5.resolve_right (not_le.mpr bad.2.2.1)
    have s6 := h6.resolve_right (not_le.mpr bad.2.2.2.1)
    have s9 := h9.resolve_right (not_le.mpr bad.2.2.2.2.1)
    have s10 := h10.resolve_right (not_le.mpr bad.2.2.2.2.2.1)
    have s11 := h11.resolve_right (not_le.mpr bad.2.2.2.2.2.2)
    have contra : (0:ℝ) = 1 := by
      linear_combination (1/3 : ℝ) * h0 + (1/3 : ℝ) * h1 + (-1/6 : ℝ) * s2 + (1/6 : ℝ) * s3 + (-1/6 : ℝ) * s5 + (1/3 : ℝ) * s6 + (-1/3 : ℝ) * s9 + (-1/3 : ℝ) * s10 + (1/3 : ℝ) * s11
    exact zero_ne_one contra
  have cut9 : 2 ≤ b2 ∨ 1 ≤ b4 ∨ 1 ≤ b5 ∨ 1 ≤ b7 ∨ 1 ≤ b8 ∨ 1 ≤ b11 := by
    by_contra! bad
    have s2 := h2.resolve_right (not_le.mpr bad.1)
    have s4 := h4.resolve_right (not_le.mpr bad.2.1)
    have s5 := h5.resolve_right (not_le.mpr bad.2.2.1)
    have s7 := h7.resolve_right (not_le.mpr bad.2.2.2.1)
    have s8 := h8.resolve_right (not_le.mpr bad.2.2.2.2.1)
    have s11 := h11.resolve_right (not_le.mpr bad.2.2.2.2.2)
    have contra : (0:ℝ) = 1 := by
      linear_combination (1/3 : ℝ) * h0 + (1/3 : ℝ) * h1 + (-1/6 : ℝ) * s2 + (-1/6 : ℝ) * s4 + (1/6 : ℝ) * s5 + (1/6 : ℝ) * s7 + (1/6 : ℝ) * s8 + (-1/3 : ℝ) * s11
    exact zero_ne_one contra
  have cut10 : 2 ≤ b2 ∨ 1 ≤ b4 ∨ 1 ≤ b7 ∨ 1 ≤ b8 ∨ 1 ≤ b12 := by
    by_contra! bad
    have s2 := h2.resolve_right (not_le.mpr bad.1)
    have s4 := h4.resolve_right (not_le.mpr bad.2.1)
    have s7 := h7.resolve_right (not_le.mpr bad.2.2.1)
    have s8 := h8.resolve_right (not_le.mpr bad.2.2.2.1)
    have s12 := h12.resolve_right (not_le.mpr bad.2.2.2.2)
    have contra : (0:ℝ) = 1 := by
      linear_combination (1/3 : ℝ) * h0 + (1/3 : ℝ) * h1 + (-1/6 : ℝ) * s2 + (-1/6 : ℝ) * s4 + (1/6 : ℝ) * s7 + (1/6 : ℝ) * s8 + (-1/6 : ℝ) * s12
    exact zero_ne_one contra
  have cut11 : 2 ≤ b2 ∨ 1 ≤ b3 ∨ 1 ≤ b4 ∨ 1 ≤ b5 ∨ 1 ≤ b8 ∨ 1 ≤ b9 ∨ 1 ≤ b11 := by
    by_contra! bad
    have s2 := h2.resolve_right (not_le.mpr bad.1)
    have s3 := h3.resolve_right (not_le.mpr bad.2.1)
    have s4 := h4.resolve_right (not_le.mpr bad.2.2.1)
    have s5 := h5.resolve_right (not_le.mpr bad.2.2.2.1)
    have s8 := h8.resolve_right (not_le.mpr bad.2.2.2.2.1)
    have s9 := h9.resolve_right (not_le.mpr bad.2.2.2.2.2.1)
    have s11 := h11.resolve_right (not_le.mpr bad.2.2.2.2.2.2)
    have contra : (0:ℝ) = 1 := by
      linear_combination (1/3 : ℝ) * h0 + (1/3 : ℝ) * h1 + (-1/6 : ℝ) * s2 + (-1/6 : ℝ) * s3 + (-1/6 : ℝ) * s4 + (1/6 : ℝ) * s5 + (1/6 : ℝ) * s8 + (1/3 : ℝ) * s9 + (-1/3 : ℝ) * s11
    exact zero_ne_one contra
  have cut12 : 2 ≤ b2 ∨ 1 ≤ b4 ∨ 1 ≤ b5 ∨ 1 ≤ b7 ∨ 1 ≤ b10 ∨ 1 ≤ b11 := by
    by_contra! bad
    have s2 := h2.resolve_right (not_le.mpr bad.1)
    have s4 := h4.resolve_right (not_le.mpr bad.2.1)
    have s5 := h5.resolve_right (not_le.mpr bad.2.2.1)
    have s7 := h7.resolve_right (not_le.mpr bad.2.2.2.1)
    have s10 := h10.resolve_right (not_le.mpr bad.2.2.2.2.1)
    have s11 := h11.resolve_right (not_le.mpr bad.2.2.2.2.2)
    have contra : (0:ℝ) = 1 := by
      linear_combination (1/3 : ℝ) * h0 + (1/3 : ℝ) * h1 + (-1/6 : ℝ) * s2 + (-1/3 : ℝ) * s4 + (1/6 : ℝ) * s5 + (1/6 : ℝ) * s7 + (1/3 : ℝ) * s10 + (-1/3 : ℝ) * s11
    exact zero_ne_one contra
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  omega

def claim4 : Prop :=
  ∃ (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ) (b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : ℕ), stressed z0 z1 z2 z3 z4 z5 z6 z7 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 ∧ b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 = 2

private theorem check4 : claim4 := by
  unfold claim4
  refine ⟨(-3 : ℝ), (3 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (-3 : ℝ), (3 : ℝ), (0 : ℝ), 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ?_⟩
  norm_num [stressed]

def claim5 : Prop :=
  (-1 : ℝ)*((-3 : ℝ)) + (-1 : ℝ)*((3 : ℝ)) + (5 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (1 : ℝ)*((3 : ℝ)) = (3 : ℝ) ∧
  (-2 : ℝ)*((-3 : ℝ)) + (8 : ℝ)*((0 : ℝ)) = (6 : ℝ) ∧
  (-2 : ℝ)*((-3 : ℝ)) + (5 : ℝ)*((0 : ℝ)) + (2 : ℝ)*((-3 : ℝ)) = (0 : ℝ) ∧
  (-2 : ℝ)*((3 : ℝ)) + (5 : ℝ)*((0 : ℝ)) + (2 : ℝ)*((3 : ℝ)) = (0 : ℝ) ∧
  (-2 : ℝ)*((-3 : ℝ)) + (-2 : ℝ)*((3 : ℝ)) + (7 : ℝ)*((0 : ℝ)) + (2 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (3 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (3 : ℝ)*((0 : ℝ)) + (2 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (3 : ℝ)*((0 : ℝ)) + (2 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (-1 : ℝ)*((-3 : ℝ)) + (4 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((-3 : ℝ)) = (0 : ℝ) ∧
  (-1 : ℝ)*((3 : ℝ)) + (4 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((3 : ℝ)) = (0 : ℝ) ∧
  (-1 : ℝ)*((-3 : ℝ)) + (-1 : ℝ)*((3 : ℝ)) + (5 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (3 : ℝ)*((0 : ℝ)) + (2 : ℝ)*((0 : ℝ)) + (2 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (-1 : ℝ)*((-3 : ℝ)) + (-1 : ℝ)*((3 : ℝ)) + (-16 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (-1 : ℝ)*((-3 : ℝ)) + (-1 : ℝ)*((3 : ℝ)) + (-4 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (1 : ℝ)*((-3 : ℝ)) + (1 : ℝ)*((3 : ℝ)) + (5 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (1 : ℝ)*((-3 : ℝ)) + (1 : ℝ)*((3 : ℝ)) = (0 : ℝ) ∧
  (1 : ℝ)*((3 : ℝ)) + (1 : ℝ)*((0 : ℝ)) = (3 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

def claim6 : Prop :=
  ∃ (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ) (b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : ℕ), stressed z0 z1 z2 z3 z4 z5 z6 z7 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 ∧ b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 + b12 = 2

private theorem check6 : claim6 := by
  unfold claim6
  refine ⟨(0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (3 : ℝ), (0 : ℝ), 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, ?_⟩
  norm_num [stressed]

def claim7 : Prop :=
  (-1 : ℝ)*((0 : ℝ)) + (-1 : ℝ)*((0 : ℝ)) + (5 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (1 : ℝ)*((3 : ℝ)) = (3 : ℝ) ∧
  (-2 : ℝ)*((0 : ℝ)) + (8 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (-2 : ℝ)*((0 : ℝ)) + (5 : ℝ)*((0 : ℝ)) + (2 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (-2 : ℝ)*((0 : ℝ)) + (5 : ℝ)*((0 : ℝ)) + (2 : ℝ)*((3 : ℝ)) = (6 : ℝ) ∧
  (-2 : ℝ)*((0 : ℝ)) + (-2 : ℝ)*((0 : ℝ)) + (7 : ℝ)*((0 : ℝ)) + (2 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (3 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (3 : ℝ)*((0 : ℝ)) + (2 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (3 : ℝ)*((0 : ℝ)) + (2 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (-1 : ℝ)*((0 : ℝ)) + (4 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (-1 : ℝ)*((0 : ℝ)) + (4 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((3 : ℝ)) = (3 : ℝ) ∧
  (-1 : ℝ)*((0 : ℝ)) + (-1 : ℝ)*((0 : ℝ)) + (5 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (3 : ℝ)*((0 : ℝ)) + (2 : ℝ)*((0 : ℝ)) + (2 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (-1 : ℝ)*((0 : ℝ)) + (-1 : ℝ)*((0 : ℝ)) + (-16 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (-1 : ℝ)*((0 : ℝ)) + (-1 : ℝ)*((0 : ℝ)) + (-4 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (1 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((0 : ℝ)) + (5 : ℝ)*((0 : ℝ)) = (0 : ℝ) ∧
  (1 : ℝ)*((0 : ℝ)) + (1 : ℝ)*((3 : ℝ)) = (3 : ℝ) ∧
  (1 : ℝ)*((3 : ℝ)) + (1 : ℝ)*((0 : ℝ)) = (3 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

def claim8 : Prop :=
  0 < (1:ℚ) ∧ (1:ℚ) < (2:ℚ) ∧
  ((2:ℚ)-(1:ℚ))/((2:ℚ)+(1:ℚ)) = (1/3:ℚ)

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

theorem constraints : (((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ (claim7 ∧ claim8)))) :=
  ⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, ⟨check7, check8⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms FluxBalance.agree
#print axioms FluxBalance.recover
#print axioms FluxBalance.valid
#print axioms FluxBalance.fixed
#print axioms FluxBalance.balanced
#print axioms FluxBalance.budget
#print axioms FluxBalance.costs
#print axioms FluxBalance.second
#print axioms FluxBalance.wall
#print axioms FluxBalance.mixed
#print axioms FluxBalance.split
#print axioms FluxBalance.defect
#print axioms FluxBalance.bound
#print axioms FluxBalance.strict
#print axioms FluxBalance.zero
#print axioms FluxBalance.radialCost
#print axioms FluxBalance.pressure
#print axioms FluxBalance.signs
#print axioms FluxPath.envelope
#print axioms FluxPath.physical
#print axioms FluxPath.partialSlope
#print axioms FluxPath.response
#print axioms FluxPath.inverse
#print axioms FluxPath.growth
#print axioms FluxPath.falling
#print axioms FluxPath.noReturn
#print axioms FluxPath.rising
#print axioms FluxPath.retune
#print axioms FluxSharp.sufficient
#print axioms FluxSharp.exampleState
#print axioms FluxSharp.unique
#print axioms FluxTrial.commute
#print axioms FluxTrial.volume
#print axioms FluxTrial.gauge
#print axioms FluxTrial.scale
#print axioms FluxTrial.exactTrial
#print axioms FluxTrial.factor
#print axioms Rescale.coefficient
#print axioms Rescale.positive
#print axioms Rescale.finite
#print axioms Rescale.drop
#print axioms Rescale.negative
#print axioms Rescale.robust
#print axioms Rescale.boundary
#print axioms MonotoneBranch.compare
#print axioms MonotoneBranch.scaleSlope
#print axioms MonotoneBranch.scaled
#print axioms Minimum.growth
#print axioms Minimum.interval
#print axioms Minimum.isolate
#print axioms Minimum.transverse
#print axioms GramFloor.sum_eq
#print axioms GramFloor.gram
#print axioms GramFloor.small
#print axioms GramFloor.floor
#print axioms GramFloor.integer
#print axioms FluxClass.realizes
#print axioms FluxClass.inverse
#print axioms FluxClass.full
