module

public import PhysicsCAS.Latent

/-! Joint observations, arbitrary response uncertainty and sharp contrast bounds. -/
@[expose] public section
noncomputable section
namespace Campaign

/-- A single chart linearizes every missing entry parallel to the chosen direction. -/
theorem completion {n : ℕ} (y f u : Fin n → ℝ) (z r : ℝ)
    (h : ∑ j, f j * u j = 1) :
    (∑ j, (y j + z * (r * f j)) * u j) = (∑ j, y j * u j) + z * r := by
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, h, mul_one]

/-- All equally thick intervals share a reading iff all pairwise differences fit.
The same latent point must be used for all coordinates of an observation. -/
theorem intervals {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) (e : ℝ) :
    (∃ y : ℝ, ∀ i, |a i - y| ≤ e) ↔ ∀ i j, a i - a j ≤ 2 * e := by
  constructor
  · rintro ⟨y,hy⟩ i j
    linarith [(abs_le.mp (hy i)).2, (abs_le.mp (hy j)).1]
  intro h
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  refine ⟨a i - e, fun j => abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [h i j]
  · linarith [hi j (Finset.mem_univ j)]

/-- Pushing an error box through an observable only costs its weighted width. -/
theorem error {n : ℕ} (a y w e : Fin n → ℝ) (hy : ∀ i, |a i - y i| ≤ e i) :
    |(∑ i, w i * a i) - ∑ i, w i * y i| ≤ ∑ i, |w i| * e i := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hy i) (abs_nonneg _)

/-- At a strict gap no common noisy value can occur. -/
theorem separate (a b y A B e : ℝ) (ha : A ≤ a) (hb : b ≤ B)
    (x : |a - y| ≤ e) (z : |b - y| ≤ e) (h : 2 * e < A - B) : False := by
  linarith [(abs_le.mp x).2, (abs_le.mp z).1]

/-- One-dimensional projections need only the segments from one vertex.
Here a and b are extreme projected vertices, c is the common vertex. -/
theorem star (a b c y : ℝ) (ha : a ≤ y) (hb : y ≤ b) :
    ∃ z : ℝ, (z = a ∨ z = b) ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ y = c + t * (z - c) := by
  rcases lt_trichotomy y c with h|h|h
  · have d : 0 < c - a := by linarith
    refine ⟨a, Or.inl rfl, (c-y)/(c-a), div_nonneg (by linarith) d.le,
      (div_le_one d).mpr (by linarith), ?_⟩
    field_simp
    ring
  · exact ⟨a, Or.inl rfl, 0, le_rfl, zero_le_one, by simpa using h⟩
  · have d : 0 < b - c := by linarith
    refine ⟨b, Or.inr rfl, (y-c)/(b-c), div_nonneg (by linarith) d.le,
      (div_le_one d).mpr (by linarith), ?_⟩
    rw [div_mul_cancel₀ _ d.ne']
    ring

end Campaign
