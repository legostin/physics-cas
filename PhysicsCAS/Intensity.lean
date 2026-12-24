module

public import PhysicsCAS.Amplitude

/-! Unpolarized measurements and recovery from a polynomial system at a regular slice. -/
@[expose] public section
noncomputable section
namespace Intensity
open Polynomial

/-- The midpoint condition is exact for arbitrarily large perturbations. -/
theorem midpoint (a b x y : ℝ) :
    (a+x)^2+(b+y)^2 = (a-x)^2+(b-y)^2 ↔ a*x + b*y = 0 := by
  constructor
  · intro e
    linear_combination e/4
  · intro e
    linear_combination 4*e

/-- A common offset and the entire quadratic signal drop out together. -/
theorem contrast (a b c d x offset : ℝ) :
    ((a+x)^2+c^2+offset)-((b+x)^2+d^2+offset) =
      (a^2+c^2)-(b^2+d^2)+2*(a-b)*x := by ring

/-- The Jacobian at zero only needs to be Vandermonde up to nonzero row
and column scalings. This proves uniqueness to all orders in z. -/
theorem unique {h : ℕ} (m r c : Fin (h+1) → ℝ)
    (inj : Function.Injective m) (hr : ∀ i, r i ≠ 0) (hc : ∀ j, c j ≠ 0)
    (p : Fin (h+1) → Fin (h+1) → ℝ[X]) (d : Fin (h+1) → ℝ[X])
    (shape : ∀ i j, (p i j).coeff 0 = r i * c j * (m i)^j.val)
    (obs : ∀ i, ∑ j, p i j * d j = 0) : ∀ j, d j = 0 := by
  have step (n : ℕ) : ∀ j, (d j).coeff n = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have layer (i j : Fin (h+1)) :
          (p i j * d j).coeff n = r i * (c j * (d j).coeff n * (m i)^j.val) := by
        rw [coeff_mul, Finset.sum_eq_single_of_mem (0,n) (by simp)]
        · change (p i j).coeff 0 * (d j).coeff n = _
          rw [shape]
          ring
        · rintro ⟨a,b⟩ hab hne
          have e : a+b=n := Finset.mem_antidiagonal.mp hab
          have lt : b < n := by
            by_contra! hn
            exact hne (Prod.ext (show a = 0 by omega) (show b = n by omega))
          simp only [ih b lt j, mul_zero]
      have evals (i) : ∑ j, (c j * (d j).coeff n) * (m i)^j.val = 0 := by
        have e := congrArg (fun q : ℝ[X] => q.coeff n) (obs i)
        simp only [finsetSum_coeff, coeff_zero, layer, ← Finset.mul_sum] at e
        exact (mul_eq_zero.mp e).resolve_left (hr i)
      intro j
      have e := Amplitude.recover (Nat.succ_pos h) (fun k => c k * (d k).coeff n) inj evals j
      exact (mul_eq_zero.mp e).resolve_left (hc j)
  intro j
  ext n
  rw [step, coeff_zero]

end Intensity
