module

public import PhysicsCAS.Transport

/-! Linear mixing, spatial returns, and calibrated interventions. -/
@[expose] public section
noncomputable section
namespace Feedback

/-- A drive in a common eigendirection can reveal only one eigenvalue.
    The scalar wave operator may include spatial derivatives. -/
theorem common {a b c d x y k : ℝ} (hx : a*x+b*y=k*x) (hy : c*x+d*y=k*y)
    (g h u L s : ℝ) (he : L+(g+h*k)*u=s) :
    x*L+(g+h*a)*(x*u)+h*b*(y*u) = x*s ∧
    y*L+h*c*(x*u)+(g+h*d)*(y*u) = y*s := by
  constructor
  · linear_combination x*he+h*u*hx
  · linear_combination y*he+h*u*hy

/-- The axial representative has the charged black hole's split eigenvalues
    when the product of its off-diagonal entries is 8 n Q². -/
theorem spectrum {b c n Q : ℝ} (h : b*c = 8*n*Q^2) (g M z : ℝ) :
    (g-z)*(g-6*M-z)-b*c = (g-3*M-z)^2-(9*M^2+8*n*Q^2) := by
  rw [h]
  ring

/-- A fixed change of fields diagonalizes the benchmark at every radius. -/
theorem rotate (g h x y : ℝ) :
    g*(3*x-y)+h*(9/4)*(x+3*y) = 3*(g+3*h/4)*x-(g-27*h/4)*y ∧
    h*(9/4)*(3*x-y)+(g-6*h)*(x+3*y) = (g+3*h/4)*x+3*(g-27*h/4)*y := by
  constructor <;> ring

/-- The contraction on the observed channel. C is the spatial correction. -/
theorem echo {b c d C Y : ℝ} (h : Y=b*c+d*d-C) :
    b*c=Y+C-d^2 := by linarith

theorem loop {b c : ℝ} (h : 0 < b*c) : b ≠ 0 ∧ c ≠ 0 :=
  ⟨left_ne_zero_of_mul h.ne',right_ne_zero_of_mul h.ne'⟩

/-- Taylor remainders for the central derivative estimators. -/
theorem stencil {d l r h p q w e f : ℝ} (hh : 0 < h)
    (h₁ : |(r-l)-2*h*p| ≤ 2*h*e)
    (h₂ : |(r+l-2*d)-h^2*q| ≤ h^2*f)
    {a b : ℝ} (hw : w=a*q+b*p) :
    |w - (a*((r+l-2*d)/h^2)+b*((r-l)/(2*h)))| ≤ |a| * f + |b| * e := by
  have m : |p-(r-l)/(2*h)| ≤ e := by
    rw [abs_sub_comm, div_sub' (by positivity), abs_div,
      abs_of_pos (show 0 < 2*h by positivity),div_le_iff₀ (by positivity)]
    convert h₁ using 1 <;> ring_nf
  have n : |q-(r+l-2*d)/h^2| ≤ f := by
    rw [abs_sub_comm, div_sub' (by positivity), abs_div,
      abs_of_pos (show 0 < h^2 by positivity),div_le_iff₀ (by positivity)]
    convert h₂ using 1 <;> ring_nf
  rw [hw,add_sub_add_comm,← mul_sub,← mul_sub]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left n (abs_nonneg a))
    (mul_le_mul_of_nonneg_left m (abs_nonneg b))

/-- Strictly necessary and sufficient point tests for upper and lower
    limits on the quadratic contribution of the central reading. -/
theorem quadratic {l h k x : ℝ} (hl : l ≤ x) (hh : x ≤ h) :
    min (k*l-l^2) (k*h-h^2) ≤ k*x-x^2 ∧
    k*x-x^2 ≤ k*(min h (max l (k/2)))-(min h (max l (k/2)))^2 := by
  constructor
  · rcases le_total k (l+h) with e | e
    · apply le_trans (min_le_right _ _)
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ x+h-k by linarith)]
    · apply le_trans (min_le_left _ _)
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ k-x-l by linarith)]
  · have hle := hl.trans hh
    rcases le_total (k/2) l with e | e
    · rw [max_eq_left e, min_eq_right hle]
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ x+l-k by linarith)]
    rw [max_eq_right e]
    rcases le_total h (k/2) with h' | h'
    · rw [min_eq_left h']
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ k-x-h by linarith)]
    rw [min_eq_right h']
    nlinarith [sq_nonneg (x-k/2)]

end Feedback
