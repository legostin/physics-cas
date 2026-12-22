module

public import PhysicsCAS.Feedback

/-! Passive time series. The two-state obstruction does not fix the poles. -/
@[expose] public section
noncomputable section
namespace Passive

/-- Cayley-Hamilton in dimension two, with any linear readout. -/
theorem recurrence (a b c d x y u v : ℝ) :
    u*(a*(a*x+b*y)+b*(c*x+d*y)) + v*(c*(a*x+b*y)+d*(c*x+d*y))
      - (a+d)*(u*(a*x+b*y)+v*(c*x+d*y)) + (a*d-b*c)*(u*x+v*y) = 0 := by
  ring

/-- If three samples obey a relation, measured deviations bound its residual. -/
theorem residual {a b c p q r u v w e : ℝ} (h : a*p+b*q+c*r=0)
    (hu : |u-p| ≤ e) (hv : |v-q| ≤ e) (hw : |w-r| ≤ e) :
    |a*u+b*v+c*w| ≤ e*(|a|+|b|+|c|) := by
  have id : a*u+b*v+c*w=a*(u-p)+b*(v-q)+c*(w-r) := by linear_combination h
  rw [id]
  apply le_trans (abs_add_le _ _)
  apply le_trans (add_le_add_left (abs_add_le _ _) _)
  rw [abs_mul,abs_mul,abs_mul]
  nlinarith only [mul_le_mul_of_nonneg_left hu (abs_nonneg a),
    mul_le_mul_of_nonneg_left hv (abs_nonneg b),mul_le_mul_of_nonneg_left hw (abs_nonneg c)]

theorem cover {a b c e l : ℝ}
    (h₀ : |a+b+c| * l ≤ e) (h₁ : |a+b-c| * l ≤ e)
    (h₂ : |a-b+c| * l ≤ e) (h₃ : |a-b-c| * l ≤ e) :
    (|a|+|b|+|c|)*l ≤ e := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb <;>
    rcases le_total 0 c with hc|hc
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc]
    rw [abs_of_nonneg (by linarith)] at h₀
    convert h₀ using 1
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonpos hc]
    rw [abs_of_nonneg (by linarith)] at h₁
    convert h₁ using 1
  · rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonneg hc]
    rw [abs_of_nonneg (by linarith)] at h₂
    convert h₂ using 1
  · rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonpos hc]
    rw [abs_of_nonneg (by linarith)] at h₃
    convert h₃ using 1
  · rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonneg hc]
    rw [abs_of_nonpos (by linarith)] at h₃
    convert h₃ using 1; ring
  · rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos hc]
    rw [abs_of_nonpos (by linarith)] at h₂
    convert h₂ using 1; ring
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonneg hc]
    rw [abs_of_nonpos (by linarith)] at h₁
    convert h₁ using 1; ring
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos hc]
    rw [abs_of_nonpos (by linarith)] at h₀
    convert h₀ using 1; ring

/-- A positive lower bound for a common annihilator excludes a smaller error. -/
theorem floor {a b c e l : ℝ} (h : 0 < |a|+|b|+|c|)
    (bound : (|a|+|b|+|c|)*l ≤ e*(|a|+|b|+|c|)) : l ≤ e := by
  rw [mul_comm e] at bound
  exact le_of_mul_le_mul_left bound h


/-- Remove the direct link in a two-field recurrence by adding a third field.
    If the auxiliary coordinate and its previous value equal r*x+s*y,
    the next one has exactly the same form. -/
theorem lift {a b c d r s p q : ℝ} (hb : p*s=b) (hc : q*r=c)
    (z k x y u v : ℝ) :
    (a-p*r)*x+p*(r*x+s*y)-k*u = a*x+b*y-k*u ∧
    (d-q*s)*y+q*(r*x+s*y)-k*v = c*x+d*y-k*v ∧
    (r*a+s*c-z*r)*x+(r*b+s*d-z*s)*y+z*(r*x+s*y)-k*(r*u+s*v)
      = r*(a*x+b*y-k*u)+s*(c*x+d*y-k*v) := by
  rw [← hb, ← hc]
  constructor
  · ring
  constructor <;> ring

/-- An intertwining map carries all launch states for arbitrarily many ticks. -/
theorem transport {X Y Z : Type*} (f : X → X) (g : Y → Y) (T : X → Y)
    (u : X → Z) (v : Y → Z) (hf : ∀ x, g (T x) = T (f x))
    (hv : ∀ x, v (T x) = u x) (x : X) (n : ℕ) :
    v (g^[n] (T x)) = u (f^[n] x) := by
  have h : g^[n] (T x) = T (f^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hf]
  rw [h, hv]

/-- Every shift of a second-order sequence is a combination of its first
    two shifts. The coefficients are common across channels and phases. -/
def Follows (a b : ℝ) (y : ℕ → ℝ) := ∀ i, y (i+2) = a*y (i+1)+b*y i

theorem shift (a b : ℝ) (k : ℕ) :
    ∃ u v : ℝ, ∀ y, Follows a b y → ∀ i, y (i+k) = u*y i+v*y (i+1) := by
  induction k with
  | zero => exact ⟨1,0,fun y _ i => by simp⟩
  | succ k ih =>
    obtain ⟨u,v,h⟩ := ih
    refine ⟨v*b,u+v*a,?_⟩
    intro y hy i
    rw [show i+k.succ = i+1+k by omega,h y hy,show i+1+1 = i+2 by omega,hy i]
    ring

theorem dependence (a b : ℝ) (k m : ℕ) :
    ∃ r s t : ℝ, 0 < |r|+|s|+|t| ∧
    ∀ y, Follows a b y → ∀ i, r*y i+s*y (i+k)+t*y (i+m)=0 := by
  obtain ⟨u,v,h⟩ := shift a b k
  obtain ⟨p,q,g⟩ := shift a b m
  by_cases hv : v = 0
  · refine ⟨-u,1,0,by positivity,?_⟩
    intro y hy i
    rw [h y hy,hv]
    ring
  · refine ⟨q*u-v*p,-q,v,by positivity,?_⟩
    intro y hy i
    rw [h y hy,g y hy]
    ring

end Passive
