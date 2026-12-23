module

public import PhysicsCAS.Causality

/-! Elementary steps in the common-law and cone-completion arguments. -/
@[expose] public section
noncomputable section
namespace Atlas

/-- A homogeneous source of degree k produces a term r^(2-2k) in f. -/
theorem integrate {k a : ℝ} (h : 2*k-3 ≠ 0) :
    -2*(1+(2-2*k))*(a/(2*(2*k-3)))=a := by
  field_simp
  ring

/-- Adding a mass term leaves the radial source unchanged. -/
theorem mass {f df M r : ℝ} (hr : 0 < r) :
    1-(f-2*M/r)-r*(df+2*M/r^2)=1-f-r*df := by
  field_simp
  ring

/-- A negative direction for the sum of the two necessary positive forms
rules out every admissible transverse completion. -/
theorem obstruction {full upper pure : ℝ} (split : full=upper+pure)
    (hu : 0 ≤ upper) (hp : 0 ≤ pure) (bad : full < 0) : False := by linarith

/-- Shorting a positive quadratic form along one coordinate preserves
nonnegativity, including when the matrix is singular. -/
theorem short {a b c : ℝ} (hc : 0 < c) (pos : ∀ s : ℝ, 0 ≤ a+2*s*b+s^2*c) :
    0 ≤ a-b^2/c := by
  have h := pos (-b/c)
  convert h using 1
  field_simp
  ring

/-- Complex rank-one subtraction in real coordinates, using the real and
imaginary components of the contracted form. -/
theorem subtract {a b d c : ℝ} (hc : 0 < c)
    (pos : ∀ s t : ℝ, 0 ≤ a+2*s*b+2*t*d+(s^2+t^2)*c) :
    0 ≤ a-(b^2+d^2)/c := by
  have h := pos (-b/c) (-d/c)
  convert h using 1
  field_simp
  ring

/-- A completed square in the two-dimensional spectator plane. -/
theorem sector {u w z : ℝ} (hu : 0 < u) (h : z^2 ≤ u*w) (x y : ℝ) :
    0 ≤ u*x^2+2*z*x*y+w*y^2 := by
  apply nonneg_of_mul_nonneg_left _ hu
  linarith [sq_nonneg (u*x+z*y), mul_le_mul_of_nonneg_right h (sq_nonneg y)]

/-- The weak-field determinant on a ray with squared charge ratio t. -/
theorem wedge {g t h : ℝ} (eq : h*(1+t^2-2*g*t)=(1-g^2)*t) :
    (1-g*t+h*t)*(t-g+h)-h^2*t=2*t-g*(1+t^2) := by
  linear_combination eq

theorem bothSigns {g t : ℝ} (hg : 0 < g) (ht : 0 ≤ t)
    (allowed : 0 ≤ 2*t-g*(1+t^2)) : 0 < t := by
  rcases ht.eq_or_lt with h|h
  · subst t
    linarith
  · exact h

end Atlas
