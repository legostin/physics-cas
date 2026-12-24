module

public import PhysicsCAS.Revise

/-! A common direction measured by probes with independent source strengths. -/
@[expose] public section
noncomputable section
namespace Coherence

/-- A positive reciprocal scale linearizes signed gains without dividing by a reading. -/
theorem perspective (x sign t l h : ℝ) (ht : 0 < t) :
    (l ≤ sign / t * x ∧ sign / t * x ≤ h) ↔
      (l * t ≤ sign * x ∧ sign * x ≤ h * t) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ ht, div_le_iff₀ ht]

/-- A shared infinitesimal perturbation gives an exact second world at finite step. -/
theorem perturb (a b t e : ℝ) (h : b = a * t) (hne : 1 + e * t ≠ 0) :
    (a + e * b) / (1 + e * t) = a := by
  rw [div_eq_iff hne, h]
  ring

/-- Pinning the reciprocal strength of the target source removes the gauge. -/
theorem infer (a b x y : ℝ) (ha : a ≠ 0)
    (hx : a * x + b = 0) (hy : a * y + b = 0) : x = y := by
  apply mul_left_cancel₀ ha
  linarith

/-- Strict points approach a face with some zero reciprocal scales.
This fact justifies using the closed relaxation for the extremal values. -/
theorem mix (a b r : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hr : 0 < r) (hu : r ≤ 1) :
    0 < (1 - r) * a + r * b :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) ha) (mul_pos hr hb)

/-- No source pair in this triangle observes two common coordinates. -/
theorem triangle (x y z a b c : ℝ) :
    (a*x) * (b*y) * (c*z) = (a*y) * (b*z) * (c*x) := by ring

/-- The same measurement record for +x and -x rules out smaller worst-case error
even for nonlinear estimators. -/
theorem two_worlds (r estimate : ℝ) :
    r ≤ max |estimate - r| |estimate - (-r)| := by
  have h := le_max_left |estimate - r| |estimate - (-r)|
  have k := le_max_right |estimate - r| |estimate - (-r)|
  linarith [(neg_le_abs (estimate - r)), le_abs_self (estimate - (-r))]

/-- Conditional on the two composition approximations, any contrast is blind
to one fixed coupling direction. a, b may also be mass-weighted means. -/
theorem composition (a b : ℝ) :
    11 * (17/10000 * (1 - 2*a) - 17/10000 * (1 - 2*b)) +
    68 * (55/100000 * a - 55/100000 * b) = 0 := by ring

end Coherence
