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
    (x0 x1 x2 x3 x4 x5 x6 : K)
    (c1_0 : ∀ x, D1 (D0 x)=D0 (D1 x))
    (f0_1 : D1 x0=0)
    (f1_0 : D0 x1=0)
    (f1_1 : D1 x1=0)
    (f2_0 : D0 x2=0)
    (f2_1 : D1 x2=0)
    (f3_0 : D0 x3=0)
    (f4_1 : D1 x4=0)
    (f5_0 : D0 x5=0)
    (f5_1 : D1 x5=0)
    (f6_0 : D0 x6=0)
    (h2_0 : D0 (x0 * x6 + x1 * x5 + x2 * x4) = 0)
    (h2_1 : D1 (x0 * x6 + x1 * x5 + x2 * x4) = 0)
    (h3_0 : D0 (x1 * x6 + x2 * x5 + x3 * x4) = 0)
    (g0 : (D0 (x0 * x4)) ≠ 0)
    (g1 : (D1 (x3 * x6)) ≠ 0) :
    ((1 : K))=0 := by
  have z10 : (D0 (D1 x0))=0 := by
    have a : (D0 (D1 x0))=0 := by rw [f0_1]; simp only [map_zero]
    exact a
  have z11 : (D0 (D1 x1))=0 := by
    have a : (D1 (D0 x1))=0 := by rw [f1_0]; simp only [map_zero]
    simpa only [c1_0] using a
  have z12 : (D0 (D1 x2))=0 := by
    have a : (D1 (D0 x2))=0 := by rw [f2_0]; simp only [map_zero]
    simpa only [c1_0] using a
  have z13 : (D0 (D1 x3))=0 := by
    have a : (D1 (D0 x3))=0 := by rw [f3_0]; simp only [map_zero]
    simpa only [c1_0] using a
  have z14 : (D0 (D1 x4))=0 := by
    have a : (D0 (D1 x4))=0 := by rw [f4_1]; simp only [map_zero]
    exact a
  have z15 : (D0 (D1 x5))=0 := by
    have a : (D1 (D0 x5))=0 := by rw [f5_0]; simp only [map_zero]
    simpa only [c1_0] using a
  have z16 : (D0 (D1 x6))=0 := by
    have a : (D1 (D0 x6))=0 := by rw [f6_0]; simp only [map_zero]
    simpa only [c1_0] using a
  have eq1 : (D0 (x0 * x6 + x1 * x5 + x2 * x4)) = (x2 * (D0 x4) + x6 * (D0 x0)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f2_1, f3_0, f4_1, f5_0, f5_1, f6_0, z10, z11, z12, z13, z14, z15, z16]
    ring
  have e1 : (x2 * (D0 x4) + x6 * (D0 x0)) = 0 := by
    rw [←eq1, h2_0]
  have eq2 : (D1 (x0 * x6 + x1 * x5 + x2 * x4)) = (x0 * (D1 x6)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f2_1, f3_0, f4_1, f5_0, f5_1, f6_0, z10, z11, z12, z13, z14, z15, z16]
    ring
  have e2 : (x0 * (D1 x6)) = 0 := by
    rw [←eq2, h2_1]
  have eq8 : (D1 (D0 (x0 * x6 + x1 * x5 + x2 * x4))) = ((D0 x0) * (D1 x6)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f2_1, f3_0, f4_1, f5_0, f5_1, f6_0, z10, z11, z12, z13, z14, z15, z16]
    ring
  have e8 : ((D0 x0) * (D1 x6)) = 0 := by
    rw [←eq8, h2_0]
    simp only [map_zero]
  have eq11 : (D1 (D0 (x1 * x6 + x2 * x5 + x3 * x4))) = ((D1 x3) * (D0 x4)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f2_1, f3_0, f4_1, f5_0, f5_1, f6_0, z10, z11, z12, z13, z14, z15, z16]
    ring
  have e11 : ((D1 x3) * (D0 x4)) = 0 := by
    rw [←eq11, h3_0]
    simp only [map_zero]
  have ag0 : (D0 (x0 * x4)) = (x0 * (D0 x4) + x4 * (D0 x0)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f2_1, f3_0, f4_1, f5_0, f5_1, f6_0, z10, z11, z12, z13, z14, z15, z16]
    ring
  have ne0 : (x0 * (D0 x4) + x4 * (D0 x0)) ≠ 0 := by rw [←ag0]; exact g0
  have ag1 : (D1 (x3 * x6)) = (x3 * (D1 x6) + x6 * (D1 x3)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f2_1, f3_0, f4_1, f5_0, f5_1, f6_0, z10, z11, z12, z13, z14, z15, z16]
    ring
  have ne1 : (x3 * (D1 x6) + x6 * (D1 x3)) ≠ 0 := by rw [←ag1]; exact g1
  have guard : (((1 : K) * (x0 * (D0 x4) + x4 * (D0 x0))) * (x3 * (D1 x6) + x6 * (D1 x3))) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero ne0) ne1)
  have law0 : ((1 : K))=0 := by
    apply mul_left_cancel₀ guard
    rw [mul_zero]
    linear_combination (x4 * (D1 x3)) * e1 +
    (x3 * (D0 x4)) * e2 +
    (x3 * x4) * e8 +
    ((-1 : K) * x2 * x4) * e11 +
    (x0 * x6) * e11
  exact law0

end Generated

#print axioms Generated.constraints
