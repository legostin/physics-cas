module

public import PhysicsCAS.Duality

/-! Algebraic checks for inverse spectra, two-channel powers and an angular ladder. -/
@[expose] public section
noncomputable section
namespace Channels

set_option maxHeartbeats 1600000

theorem spectrum (m v b : ℝ) :
    (m+v)+(m-v)=2*m ∧ (m+v)*(m-v)-b^2=m^2-(v^2+b^2) := by
  constructor <;> ring

/-- After removal of the common factor, polynomial growth restricts the
splitting to an affine function of u. The calibration fixes its intercept. -/
theorem axial {a b : ℝ} (gap : ∀ u : ℝ, (3+a*u)^2+(b*u)^2=9+4*u^2) :
    a=0 ∧ (b=2 ∨ b= -2) := by
  have p := gap 1
  have m := gap (-1)
  have h : a=0 := by linear_combination (p-m)/12
  rw [h] at p
  have eq : (b-2)*(b+2)=0 := by linear_combination p
  exact ⟨h, by rcases mul_eq_zero.mp eq with e|e <;> [left; right] <;> linarith⟩

/-- In the radial metric equation Ω = r Z removes the first derivative.
Here z1,z2 denote derivatives in tortoise coordinate and df is df/dr. -/
theorem radial {r : ℝ} (hr : r ≠ 0) (f df z z1 z2 w : ℝ) :
    (r*z2+2*f*z1+f*df*z) - 2*f/r*(r*z1+f*z) - f*w^2/r^2*(r*z) =
    r*(z2 - f/r^2*(w^2+2*f-r*df)*z) := by
  field_simp
  ring

theorem cancellation (x e k w : ℝ) :
    w^2 + 2*(1-2*x+e^2*x^2-k) - (2*x-2*e^2*x^2-2*k) =
    w^2+2-6*x+4*e^2*x^2 := by ring

/-- Off-diagonal flux cancels after the canonical rescaling. -/
theorem reciprocal (q w a z : ℝ) :
    w^2*q*z=2*q*w*(w*z/2) ∧ w/2*(4*q*a)=2*q*w*a := by
  constructor <;> ring

/-- Add this identity for real and imaginary parts of a transmitted wave. -/
theorem power {c s : ℝ} (norm : s^2=c*(1-c)) (u v : ℝ) :
    (c*u+(1-c)*v)^2 + (s*(u-v))^2 = c*u^2 + (1-c)*v^2 := by
  linear_combination (u-v)^2*norm

theorem weights {l : ℝ} (hl : 1 ≤ l) :
    9+4*(l*(l+1)-2) = (2*l+1)^2 ∧
    (1+3/(2*l+1))/2 = (l+2)/(2*l+1) := by
  constructor
  · ring
  · field_simp
    ring

/-- Index zero is the dipole. a and b are the total transmitted powers
for the two possible inputs. p is the plus eigenchannel power. -/
def Ladder (a b p : ℕ → ℝ) : Prop :=
  a 0 = p 0 ∧ b 0 = 0 ∧ ∀ n : ℕ,
  (2*(n:ℝ)+5)*a (n+1) = (n+4)*p (n+1)+(n+1)*p n ∧
  (2*(n:ℝ)+5)*b (n+1) = (n+1)*p (n+1)+(n+4)*p n

theorem telescope {a b p : ℕ → ℝ} (h : Ladder a b p) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), (2*(i:ℝ)+3)*(a i-b i)) = 3*p n := by
  induction n with
  | zero => simp [h.1,h.2.1]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    linear_combination (h.2.2 n).1 - (h.2.2 n).2

theorem nextPower {a b p : ℕ → ℝ} (h : Ladder a b p) (n : ℕ) :
    ((n:ℝ)+4)*b (n+1) = (n+1)*a (n+1)+3*p n := by
  apply mul_left_cancel₀ (show 2*(n:ℝ)+5 ≠ 0 by positivity)
  linear_combination ((n:ℝ)+4)*(h.2.2 n).2 - ((n:ℝ)+1)*(h.2.2 n).1

theorem difference {a b p c d q : ℕ → ℝ} (h : Ladder a b p) (g : Ladder c d q) :
    Ladder (a-c) (b-d) (p-q) := by
  refine ⟨by simp [h.1,g.1],by simp [h.2.1,g.2.1],?_⟩
  intro n
  simp only [Pi.sub_apply]
  constructor
  · linear_combination (h.2.2 n).1 - (g.2.2 n).1
  · linear_combination (h.2.2 n).2 - (g.2.2 n).2

/-- a, b and p may be the errors between two solutions. -/
theorem latentError {a b p : ℕ → ℝ} {ε : ℝ} (h : Ladder a b p)
    (err : ∀ i, |a i| ≤ ε) (n : ℕ) : |p n| ≤ ((n:ℝ)+2)/2*ε := by
  induction n with
  | zero => simpa [h.1] using err 0
  | succ n ih =>
    have ha := abs_le.mp (err (n+1))
    have hp := abs_le.mp ih
    have hn : 0 < (n:ℝ)+4 := by positivity
    have hu : 0 ≤ 2*(n:ℝ)+5 := by positivity
    have hv : 0 ≤ (n:ℝ)+1 := by positivity
    push_cast
    apply abs_le.mpr
    constructor
    · apply (mul_le_mul_iff_right₀ hn).mp
      linarith only [mul_le_mul_of_nonneg_left ha.1 hu,
        mul_le_mul_of_nonneg_left hp.2 hv,(h.2.2 n).1]
    · apply (mul_le_mul_iff_right₀ hn).mp
      linarith only [mul_le_mul_of_nonneg_left ha.2 hu,
        mul_le_mul_of_nonneg_left hp.1 hv,(h.2.2 n).1]

theorem predictionError {a b p : ℕ → ℝ} {ε : ℝ} (h : Ladder a b p)
    (err : ∀ i, |a i| ≤ ε) (n : ℕ) :
    |b (n+1)| ≤ ((5*(n:ℝ)+8)/(2*((n:ℝ)+4)))*ε := by
  have hn : 0 < (n:ℝ)+4 := by positivity
  have ha := abs_le.mp (err (n+1))
  have hp := abs_le.mp (latentError h err n)
  have hv : 0 ≤ (n:ℝ)+1 := by positivity
  have e : ((n:ℝ)+4)*((5*(n:ℝ)+8)/(2*((n:ℝ)+4))*ε) =
      (5*(n:ℝ)+8)/2*ε := by field_simp
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [e, ← abs_of_pos hn, ← abs_mul, nextPower h]
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha.1 hv,hp.1]
  · linarith only [mul_le_mul_of_nonneg_left ha.2 hv,hp.2]

/-- The gain is uniformly below 5/2, even for very long ladders. -/
theorem gain (n : ℕ) : (5*(n:ℝ)+8)/(2*((n:ℝ)+4)) < 5/2 := by
  rw [div_lt_iff₀ (by positivity : 0 < 2*((n:ℝ)+4))]
  linarith

/-- The radial decay estimate supplying the limit is external. -/
theorem total {a b p : ℕ → ℝ} (h : Ladder a b p)
    (tail : Filter.Tendsto p Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ =>
      ∑ i ∈ Finset.range (n+1), (2*(i:ℝ)+3)*(a i-b i)) Filter.atTop (nhds 0) := by
  simp_rw [telescope h]
  simpa using tail.const_mul (3:ℝ)

/-- Three independent unit directions cannot have a two-component Gram factor. -/
theorem obstruction {a b c d e f : ℝ}
    (ha : a^2+b^2=1) (hc : c^2+d^2=1) (he : e^2+f^2=1)
    (p : a*c+b*d=0) (q : a*e+b*f=0) (r : c*e+d*f=0) : False := by
  have h : (a^2+b^2)*(c^2+d^2)*(e^2+f^2) + 2*(a*c+b*d)*(a*e+b*f)*(c*e+d*f) =
      (a^2+b^2)*(c*e+d*f)^2+(c^2+d^2)*(a*e+b*f)^2+(e^2+f^2)*(a*c+b*d)^2 := by ring
  norm_num [ha,hc,he,p,q,r] at h

end Channels
