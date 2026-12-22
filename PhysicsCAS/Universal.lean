module

public import PhysicsCAS.Scaling

/-! Comparing implicit laws under shared multiplicative calibration. -/
@[expose] public section
noncomputable section
namespace Universal
open Set

/-- Separate the common gain from the known power of the baseline. -/
theorem transform {d s b y v w : ℝ} {k n : ℕ} :
    Scaling.rate k n (d*y) (s*b) (v*w) =
      d^k / v * (y^k/w - y^k/w*(b/y)^n * (s/d)^n) := by
  unfold Scaling.rate
  have t : s*b/(d*y) = b/y*(s/d) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [t, mul_pow, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem linearCut {a b c d z : ℝ} :
    a - b*z ≤ c - d*z ↔ a - c ≤ (b-d)*z := by
  constructor <;> intro h <;> linarith

theorem segment {a b l h t : ℝ} (h₀ : a ≤ b*l) (h₁ : a ≤ b*h)
    (ht : t ∈ Icc (0:ℝ) 1) : a ≤ b*((1-t)*l + t*h) := by
  have u := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht.2)
  have v := mul_le_mul_of_nonneg_left h₁ ht.1
  linarith

/-- Any compatible directed cycle of gain ratios has product at least one. -/
theorem cycle {ι : Type} [Fintype ι] (g r : ι → ℝ) (σ : Equiv.Perm ι)
    (positive : ∀ i, 0 < g i) (edges : ∀ i, g i ≤ r i * g (σ i)) :
    1 ≤ ∏ i, r i := by
  have step : ∏ i, g i ≤ ∏ i, r i * g (σ i) :=
    Finset.prod_le_prod₀ (fun i _ => (positive i).le) (fun i _ => edges i)
  have same : ∏ i, g (σ i) = ∏ i, g i := Equiv.prod_comp σ g
  rw [Finset.prod_mul_distrib, same] at step
  have hp : 0 < ∏ i, g i := Finset.prod_pos (fun i _ => positive i)
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using step) hp

/-- A pair of readings for any nondecreasing response. -/
theorem ordered {x y l u p q : ℝ} {f : ℝ → ℝ} (hf : Monotone f)
    (hx : x ≤ y) (hl : 0 < l) (lo : p*l ≤ f x) (hi : f y ≤ q*u) :
    p ≤ u/l*q := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hl, mul_comm u]
  exact lo.trans ((hf hx).trans hi)

/-- A lower bound on the number of different constants needed. -/
theorem distinct {a b u v : ℝ} (left : a ≤ u) (right : v ≤ b)
    (gap : u < v) : a ≠ b := (lt_of_le_of_lt left (gap.trans_le right)).ne

end Universal
