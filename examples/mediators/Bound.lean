import PhysicsCAS

namespace Mediators
open Finset

variable {I J V : Type}

/-- A quadratic inequality proved for every corner extends to a convex mixture. -/
theorem interpolate (vertices : Finset V) (w f : V → ℝ) (lower : ℝ)
    (hw : ∀ v ∈ vertices, 0 ≤ w v) (one : ∑ v ∈ vertices, w v = 1)
    (bound : ∀ v ∈ vertices, lower ≤ f v) :
    lower ≤ ∑ v ∈ vertices, w v * f v := by
  calc
    lower = ∑ v ∈ vertices, w v * lower := by rw [← sum_mul, one, one_mul]
    _ ≤ _ := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (bound v hv) (hw v hv)

/-- Each j is one mode of either type. Each i is a signed, normalized
    observational inequality. Sum the certificate over arbitrary many modes. -/
theorem dual (rows : Finset I) (modes : Finset J)
    (p b : I → ℝ) (strength : J → ℝ) (reading : I → J → ℝ) (a : ℝ)
    (pos : ∀ i ∈ rows, 0 ≤ p i)
    (data : ∀ i ∈ rows, (∑ j ∈ modes, reading i j) ≤ b i)
    (certificate : ∀ j ∈ modes, a * strength j ≤ ∑ i ∈ rows, p i * reading i j) :
    a * (∑ j ∈ modes, strength j) ≤ ∑ i ∈ rows, p i * b i := by
  rw [mul_sum]
  refine le_trans (sum_le_sum certificate) ?_
  rw [sum_comm]
  exact sum_le_sum fun i hi => by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (data i hi) (pos i hi)

theorem excluded (a b lo hi t : ℝ) (left : b < a * lo) (right : b < a * hi)
    (range : lo ≤ t ∧ t ≤ hi) (data : a * t ≤ b) : False := by
  rcases le_total 0 a with h | h
  · exact left.not_ge (le_trans (mul_le_mul_of_nonneg_left range.1 h) data)
  · exact right.not_ge (le_trans (mul_le_mul_of_nonpos_left range.2 h) data)

/-- The measured quantity is baseline plus numerator divided by 1 + correction. -/
theorem ratio (lo hi base x y : ℝ) (hy : 0 < 1 + y) :
    (lo ≤ base + x / (1 + y) ∧ base + x / (1 + y) ≤ hi) ↔
    ((lo - base) * y - x ≤ base - lo ∧ x - (hi - base) * y ≤ hi - base) := by
  rw [← sub_le_iff_le_add', ← le_sub_iff_add_le', le_div_iff₀ hy, div_le_iff₀ hy]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-- A recession direction has a positive denominator at every finite scale. -/
theorem ray (lo hi base x y t : ℝ) (hl : lo < base) (hu : base < hi) (ht : 0 ≤ t)
    (left : (lo - base) * y - x ≤ 0) (right : x - (hi - base) * y ≤ 0) :
    0 < 1 + t * y ∧ lo ≤ base + (t * x) / (1 + t * y) ∧
      base + (t * x) / (1 + t * y) ≤ hi := by
  have ypos : 0 ≤ y := by
    by_contra! hn
    have := mul_neg_of_pos_of_neg (sub_pos.mpr (hl.trans hu)) hn
    linarith
  have den : 0 < 1 + t * y := by positivity
  refine ⟨den, (ratio lo hi base (t * x) (t * y) den).mpr ?_⟩
  constructor
  · linarith [mul_nonpos_of_nonneg_of_nonpos ht left]
  · linarith [mul_nonpos_of_nonneg_of_nonpos ht right]

/-- Matched even and odd couplings give no correction to any ordinary pair.
    Under conjugation of one body the same products add. -/
theorem parity (d s q : ℝ) :
    (d * s) * (d * q) - (d * s) * (d * q) = 0 ∧
    (d * s) * (d * q) - (d * s) * (d * (-q)) = 2 * d^2 * s * q := by
  constructor <;> ring

/-- The charge (1,-1) is orthogonal to a source with equal proton and
    neutron fractions, and to deuterium regardless of its mass. -/
theorem blind (t h m u v : ℝ) :
    2*t*(1/2 - 1/2)*(h - 0) = 0 ∧ 2*t*(u - v)*(m - m) = 0 := by
  constructor <;> ring

end Mediators
#print axioms Mediators.interpolate
#print axioms Mediators.dual
#print axioms Mediators.excluded
#print axioms Mediators.ratio
#print axioms Mediators.ray
#print axioms Mediators.parity
#print axioms Mediators.blind
