module

public import PhysicsCAS.Polar

/-! Scalar steps behind the weak-field tests for hidden interactions. -/
@[expose] public section
noncomputable section
namespace Hidden

/-- A convex correction vanishing on both decompositions and at zero vanishes
at the intermediate point. The rank-one decompositions are supplied externally. -/
theorem midpoint {p n a b c d : ℝ} (hp : 2*p ≤ a+b) (hn : 2*n ≤ c+d)
    (hz : 0 ≤ p+n) (ha : a=0) (hb : b=0) (hc : c=0) (hd : d=0) : p=0 := by
  linarith

/-- The coefficient of the fourth transverse order in a quadratic form of
the real and imaginary parts of the volume. -/
theorem scale (s p q a b c : ℝ) :
    a*(s^2*p)^2 + b*(s^2*p)*(s^2*q) + c*(s^2*q)^2 =
    s^4*(a*p^2+b*p*q+c*q^2) := by ring

/-- On the selected ray the longitudinal variation can have amplitude s^4. -/
theorem ray (k s : ℝ) :
    (s^4)^2 - 2*(1+3*k*s^4/2)*s^4*s^4 + k*s^8*(1+(s^4)^2) =
    s^8*(k-1-3*k*s^4+k*s^8) := by ring

/-- Strict violation on the entire short ray, including the borderline k=1. -/
theorem threshold {k s : ℝ} (hk : k ≤ 1) (hs : 0 < s) (small : s^4 ≤ 1/4) :
    s^8*(k-1-3*k*s^4+k*s^8) < 0 := by
  have ha : 0 < 1-3*s^4+s^8 := by linarith [pow_nonneg hs.le 8]
  apply mul_neg_of_pos_of_neg (by positivity)
  have h := mul_le_mul_of_nonneg_right hk ha.le
  have hsq := mul_le_mul_of_nonneg_left small (pow_nonneg hs.le 4)
  linarith [show 0 < s^4 by positivity]

/-- The mixed derivative can be absorbed into the two nonnegative terms. -/
theorem absorb (x y k : ℝ) :
    -8*k^2*y^2 ≤ 2*x^2-8*k*x*y := by
  linarith [sq_nonneg (x-2*k*y)]

/-- After the volume and Gram norm bounds, one scalar determinant suffices
for all transverse and longitudinal amplitudes, including zero modes. -/
theorem cone {d c e : ℝ} (hd : 0 < d) (margin : e^2 ≤ 2*d*c) (u l : ℝ) :
    0 ≤ 2*d*u^2-2*e*u*l+c*l^2 := by
  apply nonneg_of_mul_nonneg_left _ hd
  linarith [sq_nonneg (2*d*u-e*l), mul_le_mul_of_nonneg_right margin (sq_nonneg l)]

/-- Convert proved bounds on a perturbation into strict quadratic energy. -/
theorem energy {q bound : ℝ} (h : |q| ≤ bound) (hb : bound < 1) :
    0 < 1+q ∧ 0 < 1-q := by
  obtain ⟨a,b⟩ := abs_le.mp h
  constructor <;> linarith

end Hidden
