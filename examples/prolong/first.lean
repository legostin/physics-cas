import PhysicsCAS.CrossBase
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
namespace Generated
open Cross

theorem constraints {K : Type} [Field K] [CharZero K]
    (D0 D1 : Op K)
    (x0 x1 x2 x3 x4 x5 : K)
    (c1_0 : ∀ x, D1 (D0 x)=D0 (D1 x))
    (f0_1 : D1 x0=0)
    (f1_0 : D0 x1=0)
    (f1_1 : D1 x1=0)
    (f2_0 : D0 x2=0)
    (f3_1 : D1 x3=0)
    (f4_0 : D0 x4=0)
    (f4_1 : D1 x4=0)
    (f5_0 : D0 x5=0)
    (h0_0 : D0 (x0 * x4 + x1 * x3) = 0)
    (h1_0 : D0 (x0 * x5 + (4 : K) * x1 * x4 + x2 * x3) = 0)
    (h1_1 : D1 (x0 * x5 + (4 : K) * x1 * x4 + x2 * x3) = 0)
    (h2_1 : D1 (x1 * x5 + x2 * x4) = 0)
    (g0 : (D0 (x0 * x3)) ≠ 0)
    (g1 : (D1 (x2 * x5)) ≠ 0) :
    (x0 * x4 + x1 * x3)=0 ∧
    (x1 * x5 + x2 * x4)=0 := by
  have eq0 : (D0 (x0 * x4 + x1 * x3)) = (x1 * (D0 x3) + x4 * (D0 x0)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f3_1, f4_0, f4_1, f5_0]
    ring
  have e0 : (x1 * (D0 x3) + x4 * (D0 x0)) = 0 := by
    rw [←eq0, h0_0]
  have eq1 : (D0 (x0 * x5 + (4 : K) * x1 * x4 + x2 * x3)) = (x2 * (D0 x3) + x5 * (D0 x0)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f3_1, f4_0, f4_1, f5_0]
    ring
  have e1 : (x2 * (D0 x3) + x5 * (D0 x0)) = 0 := by
    rw [←eq1, h1_0]
  have eq2 : (D1 (x0 * x5 + (4 : K) * x1 * x4 + x2 * x3)) = (x0 * (D1 x5) + x3 * (D1 x2)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f3_1, f4_0, f4_1, f5_0]
    ring
  have e2 : (x0 * (D1 x5) + x3 * (D1 x2)) = 0 := by
    rw [←eq2, h1_1]
  have eq3 : (D1 (x1 * x5 + x2 * x4)) = (x1 * (D1 x5) + x4 * (D1 x2)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f3_1, f4_0, f4_1, f5_0]
    ring
  have e3 : (x1 * (D1 x5) + x4 * (D1 x2)) = 0 := by
    rw [←eq3, h2_1]
  have ag0 : (D0 (x0 * x3)) = (x0 * (D0 x3) + x3 * (D0 x0)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f3_1, f4_0, f4_1, f5_0]
    ring
  have ne0 : (x0 * (D0 x3) + x3 * (D0 x0)) ≠ 0 := by rw [←ag0]; exact g0
  have ag1 : (D1 (x2 * x5)) = (x2 * (D1 x5) + x5 * (D1 x2)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f3_1, f4_0, f4_1, f5_0]
    ring
  have ne1 : (x2 * (D1 x5) + x5 * (D1 x2)) ≠ 0 := by rw [←ag1]; exact g1
  have guard : (((1 : K) * (x0 * (D0 x3) + x3 * (D0 x0))) * (x2 * (D1 x5) + x5 * (D1 x2))) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero ne0) ne1)
  have law0 : (x0 * x4 + x1 * x3)=0 := by
    apply mul_left_cancel₀ guard
    rw [mul_zero]
    linear_combination ((2 : K) * x0 * x3 * x5 * (D1 x2)) * e0 +
    ((2 : K) * x0 * x2 * x3 * (D1 x5)) * e0 +
    ((-1 : K) * x0 * x1 * x3 * (D1 x5)) * e1 +
    (x0^2 * x4 * (D1 x5)) * e1 +
    ((-1 : K) * x2 * x3 * x4 * (D0 x0)) * e2 +
    (x1 * x3 * x5 * (D0 x0)) * e2 +
    ((-1 : K) * x0 * x4 * x5 * (D0 x0)) * e2 +
    ((-1 : K) * x0 * x1 * x5 * (D0 x3)) * e2 +
    (x2 * x3^2 * (D0 x0)) * e3 +
    (x0^2 * x5 * (D0 x3)) * e3
  have law1 : (x1 * x5 + x2 * x4)=0 := by
    apply mul_left_cancel₀ guard
    rw [mul_zero]
    linear_combination ((-1 : K) * x2 * x3 * x5 * (D1 x2)) * e0 +
    (x2^2 * x3 * (D1 x5)) * e0 +
    (x0 * x5^2 * (D1 x2)) * e0 +
    ((-1 : K) * x0 * x2 * x5 * (D1 x5)) * e0 +
    (x1 * x3 * x5 * (D1 x2)) * e1 +
    ((-1 : K) * x1 * x2 * x3 * (D1 x5)) * e1 +
    ((-1 : K) * x0 * x4 * x5 * (D1 x2)) * e1 +
    (x0 * x2 * x4 * (D1 x5)) * e1 +
    ((2 : K) * x2 * x3 * x5 * (D0 x0)) * e3 +
    ((2 : K) * x0 * x2 * x5 * (D0 x3)) * e3
  exact ⟨law0, law1⟩

end Generated

#print axioms Generated.constraints
