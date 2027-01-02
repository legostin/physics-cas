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
    (x0 x1 x2 x3 : K)
    (c1_0 : ∀ x, D1 (D0 x)=D0 (D1 x))
    (f0_1 : D1 x0=0)
    (f1_0 : D0 x1=0)
    (f2_1 : D1 x2=0)
    (f3_0 : D0 x3=0)
    (h1_0 : D0 (x0 * x3 + x1 * x2) = 0)
    (h1_1 : D1 (x0 * x3 + x1 * x2) = 0)
    (g0 : (D0 (x0 * x2)) ≠ 0)
    (g1 : (D1 (x1 * x3)) ≠ 0) :
    (x0 * x3 + x1 * x2)=0 := by
  have z4 : (D0 (D1 x0))=0 := by
    have a : (D0 (D1 x0))=0 := by rw [f0_1]; simp only [map_zero]
    exact a
  have z5 : (D0 (D1 x1))=0 := by
    have a : (D1 (D0 x1))=0 := by rw [f1_0]; simp only [map_zero]
    simpa only [c1_0] using a
  have z6 : (D0 (D1 x2))=0 := by
    have a : (D0 (D1 x2))=0 := by rw [f2_1]; simp only [map_zero]
    exact a
  have z7 : (D0 (D1 x3))=0 := by
    have a : (D1 (D0 x3))=0 := by rw [f3_0]; simp only [map_zero]
    simpa only [c1_0] using a
  have eq0 : (D0 (x0 * x3 + x1 * x2)) = (x1 * (D0 x2) + x3 * (D0 x0)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f2_1, f3_0, z4, z5, z6, z7]
    ring
  have e0 : (x1 * (D0 x2) + x3 * (D0 x0)) = 0 := by
    rw [←eq0, h1_0]
  have eq1 : (D1 (x0 * x3 + x1 * x2)) = (x0 * (D1 x3) + x2 * (D1 x1)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f2_1, f3_0, z4, z5, z6, z7]
    ring
  have e1 : (x0 * (D1 x3) + x2 * (D1 x1)) = 0 := by
    rw [←eq1, h1_1]
  have eq3 : (D1 (D0 (x0 * x3 + x1 * x2))) = ((D0 x0) * (D1 x3) + (D1 x1) * (D0 x2)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f2_1, f3_0, z4, z5, z6, z7]
    ring
  have e3 : ((D0 x0) * (D1 x3) + (D1 x1) * (D0 x2)) = 0 := by
    rw [←eq3, h1_0]
    simp only [map_zero]
  have ag0 : (D0 (x0 * x2)) = (x0 * (D0 x2) + x2 * (D0 x0)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f2_1, f3_0, z4, z5, z6, z7]
    ring
  have ne0 : (x0 * (D0 x2) + x2 * (D0 x0)) ≠ 0 := by rw [←ag0]; exact g0
  have ag1 : (D1 (x1 * x3)) = (x1 * (D1 x3) + x3 * (D1 x1)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f2_1, f3_0, z4, z5, z6, z7]
    ring
  have ne1 : (x1 * (D1 x3) + x3 * (D1 x1)) ≠ 0 := by rw [←ag1]; exact g1
  have guard : (((1 : K) * (x0 * (D0 x2) + x2 * (D0 x0))) * (x1 * (D1 x3) + x3 * (D1 x1))) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero ne0) ne1)
  have law0 : (x0 * x3 + x1 * x2)=0 := by
    apply mul_left_cancel₀ guard
    rw [mul_zero]
    linear_combination ((-1 : K) * x1 * x2^2 * (D1 x1)) * e0 +
    ((2 : K) * x0 * x2 * x3 * (D1 x1)) * e0 +
    (x0 * x1 * x2 * (D1 x3)) * e0 +
    ((2 : K) * x1 * x2 * x3 * (D0 x0)) * e1 +
    ((-1 : K) * x0 * x3^2 * (D0 x0)) * e1 +
    (x0 * x1 * x3 * (D0 x2)) * e1 +
    (x1^2 * x2^2) * e3 +
    ((-2 : K) * x0 * x1 * x2 * x3) * e3 +
    (x0^2 * x3^2) * e3
  exact law0

end Generated

#print axioms Generated.constraints
