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
    (x0 x1 x2 x3 x4 : K)
    (c1_0 : ∀ x, D1 (D0 x)=D0 (D1 x))
    (f0_1 : D1 x0=0)
    (f1_0 : D0 x1=0)
    (f2_1 : D1 x2=0)
    (f3_0 : D0 x3=0)
    (f3_1 : D1 x3=0)
    (f4_0 : D0 x4=0)
    (h1_0 : D0 (x0 * x3 + x1 * x2) = 0)
    (h1_1 : D1 (x0 * x3 + x1 * x2) = 0)
    (h2_0 : D0 (x0 * x4 + x1 * x3) = 0)
    (g0 : (D0 (x0 * x2)) ≠ 0)
    (g1 : (D1 (x1 * x4)) ≠ 0) :
    ((1 : K))=0 := by
  have z6 : (D0 (D1 x0))=0 := by
    have a : (D0 (D1 x0))=0 := by rw [f0_1]; simp only [map_zero]
    exact a
  have z7 : (D0 (D1 x1))=0 := by
    have a : (D1 (D0 x1))=0 := by rw [f1_0]; simp only [map_zero]
    simpa only [c1_0] using a
  have z8 : (D0 (D1 x2))=0 := by
    have a : (D0 (D1 x2))=0 := by rw [f2_1]; simp only [map_zero]
    exact a
  have z9 : (D0 (D1 x3))=0 := by
    have a : (D1 (D0 x3))=0 := by rw [f3_0]; simp only [map_zero]
    simpa only [c1_0] using a
  have z10 : (D0 (D1 x4))=0 := by
    have a : (D1 (D0 x4))=0 := by rw [f4_0]; simp only [map_zero]
    simpa only [c1_0] using a
  have eq0 : (D0 (x0 * x3 + x1 * x2)) = (x1 * (D0 x2) + x3 * (D0 x0)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f2_1, f3_0, f3_1, f4_0, z6, z7, z8, z9, z10]
    ring
  have e0 : (x1 * (D0 x2) + x3 * (D0 x0)) = 0 := by
    rw [←eq0, h1_0]
  have eq1 : (D1 (x0 * x3 + x1 * x2)) = (x2 * (D1 x1)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f2_1, f3_0, f3_1, f4_0, z6, z7, z8, z9, z10]
    ring
  have e1 : (x2 * (D1 x1)) = 0 := by
    rw [←eq1, h1_1]
  have eq5 : (D1 (D0 (x0 * x3 + x1 * x2))) = ((D1 x1) * (D0 x2)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f2_1, f3_0, f3_1, f4_0, z6, z7, z8, z9, z10]
    ring
  have e5 : ((D1 x1) * (D0 x2)) = 0 := by
    rw [←eq5, h1_0]
    simp only [map_zero]
  have eq8 : (D1 (D0 (x0 * x4 + x1 * x3))) = ((D0 x0) * (D1 x4)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f2_1, f3_0, f3_1, f4_0, z6, z7, z8, z9, z10]
    ring
  have e8 : ((D0 x0) * (D1 x4)) = 0 := by
    rw [←eq8, h2_0]
    simp only [map_zero]
  have ag0 : (D0 (x0 * x2)) = (x0 * (D0 x2) + x2 * (D0 x0)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f2_1, f3_0, f3_1, f4_0, z6, z7, z8, z9, z10]
    ring
  have ne0 : (x0 * (D0 x2) + x2 * (D0 x0)) ≠ 0 := by rw [←ag0]; exact g0
  have ag1 : (D1 (x1 * x4)) = (x1 * (D1 x4) + x4 * (D1 x1)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f2_1, f3_0, f3_1, f4_0, z6, z7, z8, z9, z10]
    ring
  have ne1 : (x1 * (D1 x4) + x4 * (D1 x1)) ≠ 0 := by rw [←ag1]; exact g1
  have guard : (((1 : K) * (x0 * (D0 x2) + x2 * (D0 x0))) * (x1 * (D1 x4) + x4 * (D1 x1))) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero ne0) ne1)
  have law0 : ((1 : K))=0 := by
    apply mul_left_cancel₀ guard
    rw [mul_zero]
    linear_combination (x0 * (D1 x4)) * e0 +
    (x4 * (D0 x0)) * e1 +
    (x0 * x4) * e5 +
    (x1 * x2) * e8 +
    ((-1 : K) * x0 * x3) * e8
  exact law0

end Generated

#print axioms Generated.constraints
