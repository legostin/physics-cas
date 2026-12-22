import PhysicsCAS.Spectra
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace Spectra
open Real Finset

private theorem half :
    1.64872 ≤ exp (1/2) ∧ exp (1/2) ≤ 1.64873 := by
  have sq : exp (1/2) * exp (1/2) = exp 1 := by
    rw [← exp_add]
    norm_num
  constructor <;> nlinarith [exp_one_lt_d9, exp_one_gt_d9, exp_pos (1/2)]

theorem lower_gap : 0.1457 ≤ gap 1 1 2 4 (1/2) := by
  have h : 4.48 ≤ exp (3/2) := by
    rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, exp_add]
    exact le_trans (by norm_num : (4.48:ℝ) ≤ 2.7182818283*1.64872)
      (mul_le_mul exp_one_gt_d9.le half.1 (by norm_num) (exp_pos _).le)
  norm_num [gap, slope, response, width] at *
  linarith [half.2]

theorem upper_gap : 0.1457 ≤ gap 1 1 2 4 (3/2) := by
  have h : exp (-(1/2)) ≤ 0.60654 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [half.1]
  have h' : 0.2231 ≤ exp (-(3/2)) := by
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _),
        show (3:ℝ)/2 = 1 + 1/2 by norm_num, exp_add]
    have := mul_le_mul exp_one_lt_d9.le half.2 (exp_pos _).le (by norm_num)
    linarith
  norm_num [gap, slope, response, width] at *
  linarith

/-- Input errors concern the raw dimensionless force excess after the
    Newtonian background has been subtracted, with no shared offset. -/
theorem fifty_six {I : Type} (modes part : Finset I) (mass w : I → ℝ) (v err : ℝ)
    (hm : ∀ i ∈ modes, 0 ≤ mass i) (hw : ∀ i ∈ modes, 0 ≤ w i)
    (subset : part ⊆ modes)
    (off : ∀ i ∈ part, mass i ≤ 1/2 ∨ 3/2 ≤ mass i)
    (he : 0 ≤ err)
    (h1 : force 1 1 * reading modes mass w v 1 1 1 ≤ err)
    (h2 : -err ≤ force 1 2 * reading modes mass w v 1 1 2)
    (h4 : force 1 4 * reading modes mass w v 1 1 4 ≤ err) :
    (∑ i ∈ part, w i) ≤ 56 * err := by
  have bound := tail_bound (M:=1) (a:=1) (b:=2) (c:=4) modes mass w v
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm hw part subset
    (1/2) (3/2) 0.1457 (by norm_num) (by norm_num) off lower_gap upper_gap
  have reduce (t z : ℝ) (ht : 0 < t) (h : force 1 t * z ≤ err) :
      z ≤ err * exp t / (1+t) := by
    unfold force at h
    rw [neg_mul, one_mul, exp_neg] at h
    field_simp at h ⊢
    linarith
  have e1 := reduce 1 _ (by norm_num) h1
  have e2 := reduce 2 (-reading modes mass w v 1 1 2) (by norm_num)
    (by rw [mul_neg, neg_le]; exact h2)
  have e4 := reduce 4 _ (by norm_num) h4
  have x : exp 1 ≤ 2.719 := by linarith [exp_one_lt_d9]
  have y : exp 2 ≤ 2.719^2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add, sq]
    exact mul_self_le_mul_self (exp_pos _).le x
  have z : exp 4 ≤ 2.719^4 := by
    rw [show (4:ℝ) = 2+2 by norm_num, exp_add, show (2.719:ℝ)^4 = 2.719^2*2.719^2 by ring]
    exact mul_self_le_mul_self (exp_pos _).le y
  norm_num [width] at bound
  linarith [mul_le_mul_of_nonneg_left x he, mul_le_mul_of_nonneg_left y he,
    mul_le_mul_of_nonneg_left z he]

end Spectra
#print axioms Spectra.response_eq
#print axioms Spectra.rigidity
#print axioms Spectra.two_radii
#print axioms Spectra.all_radii
#print axioms Spectra.tail_bound
#print axioms Spectra.fifty_six

#print axioms Spectra.four_radii
#print axioms Spectra.force_deriv
