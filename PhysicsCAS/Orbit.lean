module

public import PhysicsCAS.Calibrate
public import Mathlib.Analysis.Real.Sqrt

/-! Two source strengths and all probes follow one local scalar law. -/
@[expose] public section
noncomputable section
namespace OrbitLaw

/-- The inverse construction works even when the second gain vanishes.
The input x is the dot product of a lifted observation row and the scaled axis. -/
theorem realize (a b r D : ℝ) (h : a - b = (1-r)*D) (hd : 0 < D) :
    ∃ g : ℝ, ∀ x : ℝ,
        (g + a / Real.sqrt D) * (x / Real.sqrt D) = x ∧
        (g + b / Real.sqrt D) * (x / Real.sqrt D) = r*x := by
  refine ⟨(D-a) / Real.sqrt D, fun x => ?_⟩
  have hs := Real.sq_sqrt hd.le
  have hp := (Real.sqrt_pos.2 hd).ne'
  rw [← add_div, ← add_div, sub_add_cancel, show D-a+b = r*D by linarith]
  constructor <;> field_simp <;> rw [hs]

/-- Closed affine inequalities with valid start and recession direction. -/
theorem ray (a b R : ℝ) (h : a+b ≥ 0) (s : b ≥ 0) (hr : R ≥ 1) :
    a + R*b ≥ 0 := by nlinarith

/-- Source contrast is observable even when the universal contribution is unknown. -/
theorem contrast (g a b : ℝ) :
    (g+a) * (a-b) = (g+a)^2 - (g+a)*(g+b) := by ring

/-- If only the ratio of gains is fixed, a change in the source law can be
absorbed by a change of the common scale. -/
theorem rescale (a b D r : ℝ) (hd : D ≠ 0) (hr : r ≠ 1)
    (h : a-b = (1-r)*D) : D = (a-b)/(1-r) ∧ 1-(a-b)/D = r := by
  have h1 : 1-r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  rw [h, mul_div_cancel_right₀ _ hd, mul_div_cancel_left₀ _ h1]
  exact ⟨rfl, by ring⟩

/-- Transferring a clock response requires no division to state the identity. -/
theorem transfer (a b x y : ℝ) :
    (a*x)*(b*y) = (b*x)*(a*y) := by ring

/-- With the compensating material shift, the mixed product z changes
by h*q. Each individual material contribution is invariant. -/
theorem material (f r c g q a e d z h : ℝ) :
    let response := fun (A E D Z : ℝ) =>
      g + (-0.00014*f + 0.00082*r + 0.00077*c)*A + 0.00055*r*E +
      0.0017*(f - 2*r)*D - 0.000014*c*Z
    response (a+h*q/55) (e-54*h*q/3025) (d+7*h*q/4675) (z+h*q) =
      response a e d z := by
  dsimp
  ring

/-- The numerator of the difference of two readings factors exactly. -/
theorem fractional (a b c d x y : ℝ) :
    (a*x+b)*(c*y+d) - (a*y+b)*(c*x+d) = (a*d-b*c)*(x-y) := by ring

/-- The denominators at two points separated by L differ by s*L,
where s is the absolute slope. B is an upper bound on the larger one. -/
theorem span (k s L B u e : ℝ) (he : 0 ≤ e)
    (hu : 0 ≤ u) (hv : 0 ≤ u-s*L) (hb : u ≤ B)
    (h : k*L ≤ 2*e*(u*(u-s*L))) (hp : 0 < k+2*e*B*s) :
    L ≤ 2*e*B^2/(k+2*e*B*s) := by
  have h1 : u*(u-s*L) ≤ B*(B-s*L) :=
    mul_le_mul hb (by linarith) hv (by linarith)
  rw [le_div_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*e by positivity)]

/-- A common scalar times two charge differences cancels, even when it vanishes. -/
theorem observed (gain shared a b c w : ℝ) (h : c + w = 0) :
    (w*shared) * (gain*(a+b)) =
      (w*shared)*(gain*a) - (b*shared)*(gain*c) := by
  linear_combination gain*b*shared*h

/-- Exact difference of two observable predictions with nonzero denominators. -/
theorem secant (d b c w d' b' c' w' : ℝ) (hw : w ≠ 0) (hw' : w' ≠ 0) :
    (d - b*c/w) - (d' - b'*c'/w') =
    (d-d') - (b-b')*(c/w) - (c-c')*(b'/w') + (w-w')*(c/w)*(b'/w') := by
  field_simp
  ring

/-- Bilinear observation without division by a possibly zero second gain. -/
theorem band (gain remote response : ℝ) :
    gain^2 * (remote * response) = (gain * response) *
      (gain^2 - gain * (gain - remote)) := by ring

theorem rectangle (f g a b : ℝ) :
    f*g - (a*g + b*f - a*b) = (f-a)*(g-b) := by ring

/-- Endpoint and cross coefficients of the lower inequality on a segment.
The upper inequality follows by negating the measured form and the bound. -/
theorem segment (x y f g h k l t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (ha : l*x ≤ f*g) (hb : l*(x+y) ≤ f*k+h*g) (hc : l*y ≤ h*k) :
    l*((1-t)*x+t*y) ≤ ((1-t)*f+t*h)*((1-t)*g+t*k) := by
  have h₀ := mul_le_mul_of_nonneg_left ha (sq_nonneg (1-t))
  have h₁ := mul_le_mul_of_nonneg_left hb (mul_nonneg (sub_nonneg.mpr hu) ht)
  have h₂ := mul_le_mul_of_nonneg_left hc (sq_nonneg t)
  linarith only [h₀, h₁, h₂]

/-- A linear reading on the chart with a rigorously bounded quadratic residual. -/
theorem proxy (f g D y a b d m : ℝ) (h : f*g = D*y) :
    b*f+a*g-m*D-a*b + m*d - d*y =
      (D-d)*(y-m) - (f-a)*(g-b) := by
  linear_combination h

/-- Two models that allow a common answer must pass the proxy cut. -/
theorem overlap (x y a b r e t : ℝ)
    (hx : |x-a| ≤ r) (hy : |y-b| ≤ r)
    (ha : |a-t| ≤ e) (hb : |b-t| ≤ e) : |x-y| ≤ 2*(e+r) := by
  rw [abs_le] at *
  constructor <;> linarith


/-- A mode is completely unconstrained at a zero driver, and unique elsewhere. -/
theorem recover (x z t : ℝ) (h : |z| ≤ |x|) :
    z = t*x ↔ x = 0 ∨ (x ≠ 0 ∧ t = z/x) := by
  by_cases hx : x = 0
  · rw [hx, abs_zero, abs_nonpos_iff] at h
    simp [hx, h]
  · rw [or_iff_right hx, and_iff_right hx, eq_div_iff hx, eq_comm]

/-- One row of a polyhedral system before and after normalizing by a positive driver. -/
theorem normalize (x a b z : ℝ) (hx : 0 < x) :
    (a ≤ b ↔ a/x ≤ b*(1/x)) ∧ x*(1/x) = 1 ∧ z*(1/x) = z/x := by
  rw [mul_one_div, mul_one_div, mul_one_div, div_self hx.ne']
  simp [div_le_div_iff_of_pos_right hx]

/-- A segment in one sign cone realizes every ratio between its endpoints. -/
theorem ratioSegment (x y a b r : ℝ) (hx : 0 < x) (hy : 0 < y)
    (ha : a/x ≤ r) (hb : r ≤ b/y) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 < (1-s)*x+s*y ∧
      (1-s)*a+s*b = r*((1-s)*x+s*y) := by
  rw [div_le_iff₀ hx] at ha
  rw [le_div_iff₀ hy] at hb
  by_cases h : a = r*x
  · exact ⟨0, by norm_num, by norm_num, by simpa using hx, by simpa using h⟩
  have hlt : a < r*x := lt_of_le_of_ne ha h
  have d : 0 < r*x-a+(b-r*y) := by linarith
  let s := (r*x-a)/(r*x-a+(b-r*y))
  have hs : 0 < s := div_pos (by linarith) d
  have hu : s ≤ 1 := (div_le_iff₀ d).mpr (by linarith)
  refine ⟨s, hs.le, hu, add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr hu) hx.le) (mul_pos hs hy), ?_⟩
  have he : s*(r*x-a+(b-r*y)) = r*x-a := div_mul_cancel₀ _ d.ne'
  linarith only [he]

/-- The free source coefficient transforms nonlinearly. Every material charge
is invariant even after an arbitrary source-specific multiple of the product.
No assertion of admissibility outside the allowed calibration ranges. -/
theorem release (f r c g q a e d t h u k : ℝ) (ha : a+h*q/55 ≠ 0) :
    let a' := a+h*q/55
    let u' := u*a/a'
    let charge := fun (A E D T U : ℝ) =>
      g + (-0.00014*f + 0.00082*r + 0.00077*c)*A + 0.00055*r*E +
      0.0017*(f - 2*r)*D - 0.000014*c*(T*q) + k*(U*A)
    charge a' (e-54*h*q/3025) (d+7*h*q/4675) (t+h) u' = charge a e d t u ∧
      ∀ gain : ℝ, u'*(-gain*a') = u*(-gain*a) := by
  dsimp
  constructor
  · rw [div_mul_cancel₀ _ ha]
    ring
  · intro gain
    rw [mul_left_comm, div_mul_cancel₀ _ ha]
    ring

end OrbitLaw
