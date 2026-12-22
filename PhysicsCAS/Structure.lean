module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-! Sign counts for static response and propagation of interval bounds. -/
@[expose] public section
noncomputable section
namespace Structure
open Finset

/-- A strict positive subspace needs at least as many positive channels.
    The negative channels may have arbitrary dimension. Negate the form
    to obtain the repulsive bound. -/
theorem count {r p n : ℕ}
    (a : (Fin r → ℝ) →ₗ[ℝ] (Fin p → ℝ))
    (b : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (h : ∀ x, x ≠ 0 → (∑ i, (b x i)^2) < ∑ i, (a x i)^2) :
    r ≤ p := by
  have inj : Function.Injective a := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra ne
    have hh := h x ne
    rw [hx] at hh
    simp at hh
    exact (not_lt.mpr (sum_nonneg (fun i _ => sq_nonneg (b x i)))) hh
  simpa using LinearMap.finrank_le_finrank_of_injective inj

/-- The contribution of a single pole to a block moment quadratic form. -/
theorem atom {r : ℕ} (u : Fin r → ℝ) (t s : ℝ) :
    (∑ i, ∑ j, u i * u j * (s * t^(i.val+j.val))) =
    s * (∑ i, u i * t^i.val)^2 := by
  rw [sq, sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

/-- A positive combination preserves a one-sided bound after division. -/
theorem upper {r : ℕ} (a b d : Fin r → ℝ) (x y : ℝ)
    (hd : ∀ i, 0 ≤ d i) (hb : 0 < ∑ i, d i * b i)
    (h : ∀ i, a i ≤ x * b i)
    (eq : y * (∑ i, d i * b i) = ∑ i, d i * a i) : y ≤ x := by
  apply le_of_mul_le_mul_right _ hb
  rw [eq, mul_sum]
  exact sum_le_sum fun i _ =>
    (mul_le_mul_of_nonneg_left (h i) (hd i)).trans_eq (by ring)

/-- Three equally spaced samples of a dressed pole. The ratio cancels. -/
theorem ratio (z h m a r : ℝ) (hz : 0 < z) (hx : 0 < z+2*h) (hm : 0 ≤ m) :
    let u := a/(z+m)
    let v := a*r/(z+h+m)
    let w := a*r^2/(z+2*h+m)
    ∃ f, u*w = v^2*f ∧ 1 ≤ f ∧ f ≤ 1+h^2/(z*(z+2*h)) := by
  have ha : 0 < z+m := by linarith
  have hb : 0 < z+h+m := by linarith
  have hc : 0 < z+2*h+m := by linarith
  refine ⟨1+h^2/((z+m)*(z+2*h+m)), ?_, ?_, ?_⟩
  · field_simp
    ring
  · exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (mul_pos ha hc).le)
  · exact add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hz hx)
      (mul_le_mul (le_add_of_nonneg_right hm) (le_add_of_nonneg_right hm) hx.le ha.le)) _

theorem enclose {u v w f a b c d g : ℝ}
    (ha : 0 < a) (hu : a ≤ u) (hu' : u ≤ b) (hc : 0 ≤ c)
    (hv : c ≤ v) (hv' : v ≤ d) (hf : 1 ≤ f) (hf' : f ≤ g)
    (eq : u*w = v^2*f) : c^2/b ≤ w ∧ w ≤ d^2*g/a := by
  have h : 0 < u := ha.trans_le hu
  have v0 := hc.trans hv
  rw [show w = v^2*f/u from (eq_div_iff h.ne').mpr (by rw [mul_comm, eq])]
  constructor
  · exact div_le_div₀ (mul_nonneg (sq_nonneg _) (by linarith))
      ((pow_le_pow_left₀ hc hv 2).trans
      (le_mul_of_one_le_right (sq_nonneg _) hf)) h hu'
  · exact div_le_div₀ (mul_nonneg (sq_nonneg _) (by linarith))
      (mul_le_mul (pow_le_pow_left₀ v0 hv' 2) hf'
      (by linarith) (sq_nonneg _)) ha hu

end Structure
