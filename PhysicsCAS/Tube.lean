module

public import PhysicsCAS.Optics

/-! Reduced equations of a cylindrical Einstein–Maxwell–scalar tube.
The chart, tensor reduction and identification of the jets are external. -/
@[expose] public section
noncomputable section
namespace Tube

/-- First three derivatives of f are represented by p, j and k.
The reduced Maxwell equation and scalar equation hold pointwise. -/
theorem reconstruct {f : ℝ} (hf : f ≠ 0) (p j k y : ℝ) :
    let t := y*(1-y)
    let s := 1-2*y
    let d := f^2+s*f*p+t*(f*j-p^2)
    let dp := 2*f*p-2*f*p+s*(p^2+f*j)+s*(f*j-p^2)+t*(f*k-p*j)
    let c := -2*j/f
    let cp := -2*(k*f-j*p)/f^2
    (1+s*p/f+t*(j*f-p^2)/f^2 = d/f^2) ∧
    (c*s+cp*t/2+dp/f^2 = 0) := by
  dsimp only
  constructor <;> field_simp
  ring

/-- For U(x) = (1+x) f(x/(1+x)), v and a represent U' and U''. -/
theorem geometry (f p j y : ℝ) (hy : 1-y ≠ 0) :
    let x := y/(1-y)
    let u := f/(1-y)
    let v := f+(1-y)*p
    let a := (1-y)^3*j
    u*v+x*u*a-x*v^2 = f^2+(1-2*y)*f*p+y*(1-y)*(f*j-p^2) ∧
    a = j*(1-y)^4/(1-y) := by
  dsimp only
  constructor <;> field_simp
  ring

/-- Magnetic and electric choices preserve the source and its derivative
at fixed integration constants, but have reciprocal optical factors. -/
theorem dual {h : ℝ} (hh : 0 < h) (p : ℝ) :
    1/(1/h) = h ∧ -p/h^2 = -(p*(1/h)^2) ∧ (1/h = h ↔ h=1) := by
  refine ⟨by field_simp, by field_simp, ?_⟩
  rw [div_eq_iff hh.ne']
  constructor
  · intro he
    have z : (h-1)*(h+1) = 0 := by linear_combination -he
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (by positivity))
  · rintro rfl
    norm_num

/-- The metric fixes w = (1-a)/h + a*h. For a mixed field it restricts
the electric fraction a even before opening an optical observation. -/
theorem mixture {h a w : ℝ} (hh : 0 < h) (eq : (1-a)/h + a*h = w) :
    4*a*(1-a) ≤ w^2 ∧ a*(h^2-1)=w*h-1 := by
  have hz : 1-a+a*h^2=w*h := by
    field_simp at eq
    linear_combination eq
  refine ⟨?_, by linear_combination hz⟩
  apply le_of_mul_le_mul_right _ (pow_pos hh 2)
  linear_combination sq_nonneg (1-a-a*h^2) + (1-a+a*h^2+w*h)*hz

/-- A strictly positive discriminant gives two local branches. The
    derivative identity matches the scalar source at fixed charges. -/
theorem branch {w a z h : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hz : z^2 = w^2-4*a*(1-a)) (eq : 2*a*h = w+z) :
    (1-a)/h + a*h = w := by
  have hu : 4*a*(1-a+a*h^2-w*h) = 0 := by
    linear_combination (2*a*h-w+z)*eq + hz
  have hv := (mul_eq_zero.mp hu).resolve_left (by positivity)
  field_simp
  linear_combination hv

theorem source {a h w u v : ℝ} (hh : 0 < h)
    (eq : (1-a)/h + a*h = w) (der : 2*a*h*u = v*h+w*u) :
    (a-(1-a)/h^2)*u = v := by
  have hz := (mixture hh eq).2
  field_simp
  linear_combination h*der - u*hz

def density (b y : ℝ) : ℝ :=
  1+b-4*b*(y*(1-y))-b^2*(y*(1-y))^2

theorem symmetric (b y : ℝ) :
    let t := y*(1-y)
    let f := 1+b*t
    let p := b*(1-2*y)
    f^2+(1-2*y)*f*p+t*(f*(-2*b)-p^2) = density b y ∧
    density b (1-y) = density b y ∧ density b (1/2) = 1-b^2/16 := by
  dsimp only
  unfold density
  constructor
  · ring
  constructor <;> ring

/-- A sharp global floor attained at y = 1/2. -/
theorem floor {b : ℝ} (hb : 0 < b) {y : ℝ} (hl : 0 ≤ y) (hr : y ≤ 1) :
    1-b^2/16 ≤ density b y := by
  have h : 0 ≤ 1-y := sub_nonneg.mpr hr
  have he : density b y = 1-b^2/16+b*(y-1/2)^2*(4+b*(1/4+y*(1-y))) := by
    unfold density
    ring
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

theorem admissible {b : ℝ} (hb : 0 < b) :
    (∀ y : ℝ, 0 ≤ y → y ≤ 1 → 0 < density b y) ↔ b < 4 := by
  constructor
  · intro h
    have h0 := h (1/2) (by norm_num) (by norm_num)
    unfold density at h0
    by_contra! h4
    have h1 : 0 ≤ (b-4)*(b+4) := mul_nonneg (sub_nonneg.mpr h4) (by positivity)
    linarith
  · intro h4 y hl hr
    have h1 : 0 < (4-b)*(4+b) := mul_pos (sub_pos.mpr h4) (by positivity)
    exact lt_of_lt_of_le (by linarith) (floor hb hl hr)

theorem paired {h a c : ℝ} (hc : 0 < c) (ha : 0 < a) (eq : h=a*c) :
    (a*c)*(a/c)=a^2 ∧ h/a=c := by
  subst h
  constructor <;> field_simp

end Tube
