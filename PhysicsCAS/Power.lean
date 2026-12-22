module

public import PhysicsCAS.Response
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Roots

/-! Complex detector outputs, uncertain calibration and spectral discrimination. -/
@[expose] public section
noncomputable section

namespace Power
open Polynomial

theorem modulus (a b c d z : ℝ) :
    (a*c+z*b*d)^2 + z*(b*c-a*d)^2 = (a^2+z*b^2)*(c^2+z*d^2) := by
  ring

theorem strip {l h x g b e y : ℝ} (hg : 0 ≤ g) (hl : l ≤ x) (hh : x ≤ h)
    (hy : |g*x+b-y| ≤ e) : g*l+b ≤ y+e ∧ -g*h-b ≤ e-y := by
  obtain ⟨a, c⟩ := abs_le.mp hy
  constructor
  · linear_combination c + mul_le_mul_of_nonneg_left hl hg
  · linear_combination a + mul_le_mul_of_nonneg_left hh hg

theorem paired {a b y e : ℝ} (ha : |a-y| ≤ e) (hb : |b-y| ≤ e) :
    |a-b| ≤ 2*e := by
  obtain ⟨l, h⟩ := abs_le.mp ha
  obtain ⟨s, t⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linear_combination l+t, by linear_combination h+s⟩

/-- Clearing two regular denominators leaves a linear combination of three columns. -/
theorem clear {n d m f g h b c : ℝ} (hd : d ≠ 0) (hf : f ≠ 0)
    (he : g*(n/d)+b = h*(m/f)+c) :
    g*(n*f) + (-h)*(m*d) + (b-c)*(d*f) = 0 := by
  field_simp at he
  linear_combination he

def poly {n : ℕ} (v : Fin n → ℝ) (x : ℝ) := ∑ i : Fin n, v i*x^i.val

/-- Any n distinct samples suffice if a minor of the three coefficient columns
is nonzero. The first gain is only assumed nonzero. -/
theorem obstruction {n : ℕ} (a b c : Fin n → ℝ) (i j k : Fin n)
    (hm : a i*(b j*c k-b k*c j)-a j*(b i*c k-b k*c i)+a k*(b i*c j-b j*c i) ≠ 0)
    {g h t : ℝ} (hg : g ≠ 0) {x : Fin n → ℝ} (hx : Function.Injective x)
    (he : ∀ r, g*poly a (x r)+h*poly b (x r)+t*poly c (x r) = 0) : False := by
  classical
  let v := fun r => g*a r + h*b r + t*c r
  have e : ofFn n v = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
    · intro r
      rw [ofFn_eq_sum_monomial, eval_finsetSum]
      simpa only [poly, v, eval_monomial, add_mul, mul_assoc, Finset.sum_add_distrib,
        ← Finset.mul_sum] using he r
    · rw [Fintype.card_fin]
      exact ofFn_natDegree_lt (Nat.succ_le_of_lt ((Nat.zero_le i.val).trans_lt i.isLt)) v
  have zero (u : Fin n) : g*a u + h*b u + t*c u = 0 := by
    have f := ofFn_coeff_eq_val_of_lt v u.isLt
    rw [e, coeff_zero] at f
    exact f.symm
  apply mul_ne_zero hg hm
  linear_combination (b j*c k-b k*c j)*zero i - (b i*c k-b k*c i)*zero j +
    (b i*c j-b j*c i)*zero k

end Power
