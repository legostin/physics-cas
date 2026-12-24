module

public import PhysicsCAS.Campaign

/-! Shared changes to response laws on a graph of physical states. -/
@[expose] public section
noncomputable section
namespace Revise

def change {α : Type*} (F : α → ℝ) (a b : α) := F b - F a

/-- An arbitrary law on the observed features cannot split equal transitions. -/
theorem parallel {α : Type*} (F : α → ℝ) (a b c d : α)
    (h : a = c) (k : b = d) : change F a b = change F c d := by rw [h,k]

theorem cycle {α : Type*} (F : α → ℝ) (a b c : α) :
    change F a b + change F b c = change F a c := by unfold change; ring

/-- If the library can vary on a test edge while fixing the training edges,
its extrapolation has no finite bound without another restriction. -/
theorem invisible {α ι : Type*} (F H : α → ℝ) (a b : ι → α) (c d : α)
    (h : ∀ i, change H (a i) (b i) = 0) (k : change H c d = 1) (z : ℝ) :
    ∃ t : ℝ, (∀ i, change (fun x => F x + t * H x) (a i) (b i) = change F (a i) (b i)) ∧
      change (fun x => F x + t * H x) c d = z := by
  have eq (x y : α) (t : ℝ) :
      change (fun i => F i + t * H i) x y = change F x y + t * change H x y := by
    unfold change
    ring
  refine ⟨z - change F c d, fun i => ?_, ?_⟩
  · rw [eq, h i, mul_zero, add_zero]
  · rw [eq, k]
    ring

/-- Positive prices in an exact dual equality determine tight constraints. -/
theorem tight {n : ℕ} (price slack : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ price i) (hs : ∀ i, 0 ≤ slack i)
    (h : ∑ i, price i * slack i = 0) (j : Fin n) (hj : 0 < price j) :
    slack j = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hp i) (hs i))).mp h j (Finset.mem_univ j)
  exact (mul_eq_zero.mp hz).resolve_left hj.ne'

/-- Reweighting a normalized response for a specified non-blind profile. -/
theorem coupling (b u : ℝ) (h : u ≠ 0) : (1 / u) * b * u = b := by
  field_simp

theorem charged_energy (N γ a : ℝ) :
    N * γ + a = 1 + (N - 1) + (γ - 1) + a + (N - 1) * (γ - 1) := by ring

end Revise
