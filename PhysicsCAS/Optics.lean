module

public import PhysicsCAS.Scatter
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Axial optics on a diagonal background. Positive monomial certificates. -/
@[expose] public section
noncomputable section
namespace Optics

/-- No axial birefringence is equivalent to one common ratio εᵢ / μᵢ. -/
theorem axial {e f g u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    (f*w=g*v ∧ g*u=e*w ∧ e*v=f*u) ↔ (e/u=f/v ∧ f/v=g/w) := by
  rw [div_eq_div_iff hu.ne' hv.ne', div_eq_div_iff hv.ne' hw.ne']
  constructor
  · rintro ⟨p,_,q⟩
    exact ⟨q,p⟩
  · rintro ⟨q,p⟩
    refine ⟨p, ?_, q⟩
    apply mul_right_cancel₀ hv.ne'
    linear_combination -u*p - w*q

/-- When scalar slownesses nx,ny,nz are known, the two axial indices and
admittances have to agree with the same background. -/
theorem reduce {x y z h : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hh : 0 < h) :
    (h*(x*z/y))*((x*y/z)/h) = x^2 ∧
    (h*(x*z/y))/((x*y/z)/h) = (h*z/y)^2 ∧
    (h*z/y)*(h*x/z)*(h*y/x) = h^3 := by
  refine ⟨?_,?_,?_⟩ <;> field_simp

/-- Positive cyclic admittances with product h³ always admit a realization.
x is a free common slowness scale. -/
theorem realize {p q r h x : ℝ} (_hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hh : 0 < h) (hx : 0 < x) (eq : p*q*r=h^3) :
    ∃ y z : ℝ, 0 < y ∧ 0 < z ∧ p=h*z/y ∧ q=h*x/z ∧ r=h*y/x := by
  refine ⟨r*x/h,h*x/q,by positivity,by positivity,?_,?_,?_⟩
  · field_simp
    linear_combination eq
  · field_simp
  · field_simp

theorem reflect {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((a-b)/(a+b))^2 = ((1/a-1/b)/(1/a+1/b))^2 ∧
    (1-(a-b)/(a+b))/(1+(a-b)/(a+b)) = b/a := by
  constructor
  · rw [Scatter.dual ha hb, neg_sq]
  · have h : 1 + (a-b)/(a+b) = 2*a/(a+b) := by field_simp; ring
    rw [h]
    field_simp
    ring

/-- A shared reading with multiplicative error q gives both ratio bounds. -/
theorem paired {a b q t : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (la : a/q ≤ t) (ua : t ≤ a*q) (lb : b/q ≤ t) (ub : t ≤ b*q) :
    a/b ≤ q^2 ∧ b/a ≤ q^2 := by
  rw [div_le_iff₀ hb, div_le_iff₀ ha]
  constructor
  · linear_combination (div_le_iff₀ hq).mp (la.trans ub)
  · linear_combination (div_le_iff₀ hq).mp (lb.trans ua)

/-- A resolved contrast and a small one force an integer exponent to vanish. -/
theorem gap {t s w B k : ℝ} {m : ℤ} (hb : 0 ≤ B) (hk : |k| ≤ B)
    (signal : s ≤ |k*t|) (noise : |(m : ℝ)*t| ≤ w) (sep : B*w < s) : m = 0 := by
  by_contra h
  have hl : (1 : ℤ) ≤ |m| := Int.add_one_le_of_lt (abs_pos.mpr h)
  have hl' : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hl
  rw [abs_mul] at signal noise
  have hw := (le_mul_of_one_le_left (abs_nonneg t) hl').trans noise
  exact sep.not_ge (signal.trans (mul_le_mul hk hw (abs_nonneg t) hb))

/-- Equality to scalar propagation in five ordered channels leaves just
one direction among six electric and magnetic exponents. -/
theorem exponents {a b c d e f : ℤ}
    (bf : b+f=0) (ce : c+e=0) (af : a+f=0) (cd : c+d=0) (ae : a+e=0) :
    b=a ∧ c=a ∧ d= -a ∧ e= -a ∧ f= -a ∧ b+d=0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

/-- The resolved cyclic product and five nearly coinciding slowness ratios
fix the direction for every integer box satisfying the strict separation.
Here t = log H. The input contrasts use squared admittances and indices. -/
theorem rigidity {a b c d e f : ℤ} {K : ℕ} {t U S : ℝ}
    (ha : |a| ≤ K) (hb : |b| ≤ K) (hc : |c| ≤ K)
    (hd : |d| ≤ K) (he : |e| ≤ K) (hf : |f| ≤ K)
    (hu : 0 < U) (hs : U^(6*K) < S)
    (signal : Real.log S ≤ |((a+b+c-d-e-f : ℤ) : ℝ)*t|)
    (bf : |((b+f : ℤ) : ℝ)*t| ≤ Real.log U)
    (ce : |((c+e : ℤ) : ℝ)*t| ≤ Real.log U)
    (af : |((a+f : ℤ) : ℝ)*t| ≤ Real.log U)
    (cd : |((c+d : ℤ) : ℝ)*t| ≤ Real.log U)
    (ae : |((a+e : ℤ) : ℝ)*t| ≤ Real.log U) :
    b=a ∧ c=a ∧ d= -a ∧ e= -a ∧ f= -a ∧ b+d=0 := by
  have sep := Real.log_lt_log (pow_pos hu _) hs
  rw [Real.log_pow] at sep
  have cap : |a+b+c-d-e-f| ≤ (↑(6*K : ℕ) : ℤ) := by
    simp only [abs_le] at ha hb hc hd he hf ⊢
    omega
  have bound : |((a+b+c-d-e-f : ℤ) : ℝ)| ≤ (↑(6*K : ℕ) : ℝ) := by exact_mod_cast cap
  have force {m : ℤ} (h : |(m : ℝ)*t| ≤ Real.log U) : m=0 :=
    gap (Nat.cast_nonneg _) bound signal h sep
  exact exponents (force bf) (force ce) (force af) (force cd) (force ae)

/-- A signed row of the exponent matrix with a positive rational upper bound. -/
def Bound (x : ℝ) (q : ℚ) := 0 < q ∧ x ≤ Real.log (q : ℝ)

theorem Bound.join {x y : ℝ} {a b : ℚ} (h : Bound x a) (k : Bound y b) :
    Bound (x+y) (a*b) := by
  refine ⟨mul_pos h.1 k.1,?_⟩
  have ha : 0 < (a : ℝ) := by exact_mod_cast h.1
  have hb : 0 < (b : ℝ) := by exact_mod_cast k.1
  rw [Rat.cast_mul, Real.log_mul ha.ne' hb.ne']
  exact add_le_add h.2 k.2

theorem Bound.repeatRow {x : ℝ} {a : ℚ} (h : Bound x a) (n : ℕ) :
    Bound (n*x) (a^n) := by
  refine ⟨pow_pos h.1 n,?_⟩
  rw [Rat.cast_pow,Real.log_pow]
  exact mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg n)

theorem impossible {x : ℝ} {q : ℚ} (h : Bound x q) (zero : x = 0) (gap : q < 1) : False := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast h.1
  have h1 : (q : ℝ) < 1 := by exact_mod_cast gap
  exact (Real.log_neg hq h1).not_ge (zero ▸ h.2 : 0 ≤ Real.log (q : ℝ))

end Optics
