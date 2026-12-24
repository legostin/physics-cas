module

public import PhysicsCAS.Intensity

/-! Projection of a separable contribution and exact elimination of bounded readings. -/
@[expose] public section
noncomputable section
namespace Latent

/-- A normalized normal detects the response of the removed rank-one term. -/
theorem projection {n : ℕ} (y v u : Fin n → ℝ) (a : ℝ)
    (h : ∑ j, v j * u j = 1) :
    (∑ j, (y j - a * v j) * u j) = 0 ↔ (∑ j, y j * u j) = a := by
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, h, mul_one,
    sub_eq_zero]

/-- With a blind normal, adding any multiple of the profile preserves the relation. -/
theorem blind {n : ℕ} (y v u : Fin n → ℝ) (a : ℝ)
    (h : ∑ j, v j * u j = 0) :
    (∑ j, (y j - a * v j) * u j) = ∑ j, y j * u j := by
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, h, mul_zero,
    sub_zero]

/-- A scalar projection of independent symmetric uncertainty intervals fills
its entire support interval. Weights already include the uncertainty scales. -/
theorem interval {n : ℕ} (w : Fin n → ℝ) (y : ℝ) :
    (∃ x : Fin n → ℝ, (∀ i, |x i| ≤ 1) ∧ (∑ i, w i * x i) = y) ↔
      |y| ≤ ∑ i, |w i| := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hx i)
  intro hy
  by_cases hz : (∑ i, |w i|) = 0
  · rw [hz] at hy
    exact ⟨fun _ => 0, by simp, by simp [abs_nonpos_iff.mp hy]⟩
  have hp : 0 < ∑ i, |w i| := lt_of_le_of_ne ((abs_nonneg y).trans hy) (Ne.symm hz)
  let r := y / ∑ i, |w i|
  have hr : |r| ≤ 1 := by
    dsimp [r]
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    exact hy
  refine ⟨fun i => if 0 ≤ w i then r else -r, ?_, ?_⟩
  · intro i
    dsimp only
    split <;> simpa using hr
  calc
    _ = ∑ i, |w i| * r := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only
      split
      · next h => rw [abs_of_nonneg h]
      · next h => rw [abs_of_neg (lt_of_not_ge h), neg_mul, mul_neg]
    _ = y := by
      rw [← Finset.sum_mul]
      exact mul_div_cancel₀ y hz

/-- At the two uncertainty endpoints, an affine determinant keeps a
certified sign throughout the interval. -/
theorem interpolate (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ a + t * (b - a) := by
  rw [show a + t*(b-a) = (1-t)*a + t*b by ring]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu) ha) (mul_nonneg ht hb)

end Latent
