module

public import PhysicsCAS.Coherence

/-! Shared multiplicative uncertainty in response coefficients. -/
@[expose] public section
noncomputable section
namespace Calibrate

/-- Includes the singular stratum where the driver vanishes. -/
theorem product (d z : ℝ) : |z| ≤ |d| ↔ ∃ t : ℝ, |t| ≤ 1 ∧ z = t*d := by
  constructor
  · intro h
    by_cases hd : d = 0
    · rw [hd, abs_zero, abs_nonpos_iff] at h
      exact ⟨0, by simp, by simp [h]⟩
    · refine ⟨z/d, ?_, (div_mul_cancel₀ z hd).symm⟩
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hd), one_mul]
      exact h
  · rintro ⟨t, ht, rfl⟩
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg d) ht

/-- A large common offset in the driver realizes both signs of a lifted displacement. -/
theorem offset (u d z : ℝ) (h : |d| + |z| ≤ |u|) :
    |z| ≤ |u + d| ∧ |-z| ≤ |u - d| := by
  have a := abs_sub (u + d) d
  have b := abs_add_le (u - d) d
  rw [add_sub_cancel_right] at a
  rw [sub_add_cancel] at b
  rw [abs_neg]
  constructor <;> linarith

theorem overlap (x y e : ℝ) : |x-y| ≤ 2*e ↔
    ∃ c : ℝ, |x-c| ≤ e ∧ |y-c| ≤ e := by
  simp only [abs_le]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨(x+y)/2, by constructor <;> linarith, by constructor <;> linarith⟩
  · rintro ⟨c,⟨a,b⟩,⟨h,k⟩⟩
    constructor <;> linarith

theorem lower (x y estimate : ℝ) :
    (x-y)/2 ≤ max |estimate-x| |estimate-y| := by
  have h := le_max_left |estimate-x| |estimate-y|
  have k := le_max_right |estimate-x| |estimate-y|
  linarith [neg_le_abs (estimate-x), le_abs_self (estimate-y)]

theorem upper (x y v : ℝ) (h : y ≤ v) (k : v ≤ x) :
    |(x+y)/2-v| ≤ (x-y)/2 := by
  rw [abs_le]
  constructor <;> linarith

/-- Composition dependence of the former null direction, including mixtures.
f is the mean of F and r the mean of F Z/A. -/
theorem mass (f r : ℝ) :
    11 * (0.0017 * (f - 2*r)) + 68 * (0.00055 * r) = 0.0187 * f := by ring

/-- Exact degeneracy of the four approximate charges with variable Coulomb coefficient.
f, r, c denote arbitrary averages or contrasts of F, F Z/A, F Z(Z-1) A^(-4/3). -/
theorem compensation (f r c : ℝ) :
    (-0.00014*f + 0.00082*r + 0.00077*c) +
    7/85 * (0.0017 * (f - 2*r)) - 54/55 * (0.00055*r) -
    11/2 * (0.00014*c) = 0 := by ring

end Calibrate
