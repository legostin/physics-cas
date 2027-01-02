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
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : K)
    (c1_0 : ∀ x, D1 (D0 x)=D0 (D1 x))
    (f0_1 : D1 x0=0)
    (f1_0 : D0 x1=0)
    (f1_1 : D1 x1=0)
    (f2_0 : D0 x2=0)
    (f2_1 : D1 x2=0)
    (f3_0 : D0 x3=0)
    (f3_1 : D1 x3=0)
    (f4_0 : D0 x4=0)
    (f5_1 : D1 x5=0)
    (f6_0 : D0 x6=0)
    (f6_1 : D1 x6=0)
    (f7_0 : D0 x7=0)
    (f7_1 : D1 x7=0)
    (f8_0 : D0 x8=0)
    (f8_1 : D1 x8=0)
    (f9_0 : D0 x9=0)
    (h1_0 : D0 (x0 * x6 + x1 * x5) = 0)
    (h2_0 : D0 (x0 * x7 + x1 * x6 + x2 * x5) = 0)
    (h3_0 : D0 (x0 * x8 + x1 * x7 + x2 * x6 + x3 * x5) = 0)
    (h4_0 : D0 (x0 * x9 + x1 * x8 + x2 * x7 + x3 * x6 + x4 * x5) = 0)
    (h4_1 : D1 (x0 * x9 + x1 * x8 + x2 * x7 + x3 * x6 + x4 * x5) = 0)
    (h5_1 : D1 (x1 * x9 + x2 * x8 + x3 * x7 + x4 * x6) = 0)
    (h6_1 : D1 (x2 * x9 + x3 * x8 + x4 * x7) = 0)
    (h7_1 : D1 (x3 * x9 + x4 * x8) = 0)
    (g0 : (D0 (x0 * x5)) ≠ 0)
    (g1 : (D1 (x4 * x9)) ≠ 0) :
    (x0 * x6 + x1 * x5)=0 ∧
    (x0 * x7 + x1 * x6 + x2 * x5)=0 ∧
    (x0 * x8 + x1 * x7 + x2 * x6 + x3 * x5)=0 ∧
    (x0 * x9 + x1 * x8 + x2 * x7 + x3 * x6 + x4 * x5)=0 ∧
    (x1 * x9 + x2 * x8 + x3 * x7 + x4 * x6)=0 ∧
    (x2 * x9 + x3 * x8 + x4 * x7)=0 ∧
    (x3 * x9 + x4 * x8)=0 := by
  have z16 : (D0 (D1 x0))=0 := by
    have a : (D0 (D1 x0))=0 := by rw [f0_1]; simp only [map_zero]
    exact a
  have z17 : (D0 (D1 x1))=0 := by
    have a : (D1 (D0 x1))=0 := by rw [f1_0]; simp only [map_zero]
    simpa only [c1_0] using a
  have z18 : (D0 (D1 x2))=0 := by
    have a : (D1 (D0 x2))=0 := by rw [f2_0]; simp only [map_zero]
    simpa only [c1_0] using a
  have z19 : (D0 (D1 x3))=0 := by
    have a : (D1 (D0 x3))=0 := by rw [f3_0]; simp only [map_zero]
    simpa only [c1_0] using a
  have z20 : (D0 (D1 x4))=0 := by
    have a : (D1 (D0 x4))=0 := by rw [f4_0]; simp only [map_zero]
    simpa only [c1_0] using a
  have z21 : (D0 (D1 x5))=0 := by
    have a : (D0 (D1 x5))=0 := by rw [f5_1]; simp only [map_zero]
    exact a
  have z22 : (D0 (D1 x6))=0 := by
    have a : (D1 (D0 x6))=0 := by rw [f6_0]; simp only [map_zero]
    simpa only [c1_0] using a
  have z23 : (D0 (D1 x7))=0 := by
    have a : (D1 (D0 x7))=0 := by rw [f7_0]; simp only [map_zero]
    simpa only [c1_0] using a
  have z24 : (D0 (D1 x8))=0 := by
    have a : (D1 (D0 x8))=0 := by rw [f8_0]; simp only [map_zero]
    simpa only [c1_0] using a
  have z25 : (D0 (D1 x9))=0 := by
    have a : (D1 (D0 x9))=0 := by rw [f9_0]; simp only [map_zero]
    simpa only [c1_0] using a
  have eq0 : (D0 (x0 * x6 + x1 * x5)) = (x1 * (D0 x5) + x6 * (D0 x0)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f2_1, f3_0, f3_1, f4_0, f5_1, f6_0, f6_1, f7_0, f7_1, f8_0, f8_1, f9_0, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25]
    ring
  have e0 : (x1 * (D0 x5) + x6 * (D0 x0)) = 0 := by
    rw [←eq0, h1_0]
  have eq1 : (D0 (x0 * x7 + x1 * x6 + x2 * x5)) = (x2 * (D0 x5) + x7 * (D0 x0)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f2_1, f3_0, f3_1, f4_0, f5_1, f6_0, f6_1, f7_0, f7_1, f8_0, f8_1, f9_0, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25]
    ring
  have e1 : (x2 * (D0 x5) + x7 * (D0 x0)) = 0 := by
    rw [←eq1, h2_0]
  have eq2 : (D0 (x0 * x8 + x1 * x7 + x2 * x6 + x3 * x5)) = (x3 * (D0 x5) + x8 * (D0 x0)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f2_1, f3_0, f3_1, f4_0, f5_1, f6_0, f6_1, f7_0, f7_1, f8_0, f8_1, f9_0, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25]
    ring
  have e2 : (x3 * (D0 x5) + x8 * (D0 x0)) = 0 := by
    rw [←eq2, h3_0]
  have eq3 : (D0 (x0 * x9 + x1 * x8 + x2 * x7 + x3 * x6 + x4 * x5)) = (x4 * (D0 x5) + x9 * (D0 x0)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f2_1, f3_0, f3_1, f4_0, f5_1, f6_0, f6_1, f7_0, f7_1, f8_0, f8_1, f9_0, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25]
    ring
  have e3 : (x4 * (D0 x5) + x9 * (D0 x0)) = 0 := by
    rw [←eq3, h4_0]
  have eq4 : (D1 (x0 * x9 + x1 * x8 + x2 * x7 + x3 * x6 + x4 * x5)) = (x0 * (D1 x9) + x5 * (D1 x4)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f2_1, f3_0, f3_1, f4_0, f5_1, f6_0, f6_1, f7_0, f7_1, f8_0, f8_1, f9_0, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25]
    ring
  have e4 : (x0 * (D1 x9) + x5 * (D1 x4)) = 0 := by
    rw [←eq4, h4_1]
  have eq5 : (D1 (x1 * x9 + x2 * x8 + x3 * x7 + x4 * x6)) = (x1 * (D1 x9) + x6 * (D1 x4)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f2_1, f3_0, f3_1, f4_0, f5_1, f6_0, f6_1, f7_0, f7_1, f8_0, f8_1, f9_0, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25]
    ring
  have e5 : (x1 * (D1 x9) + x6 * (D1 x4)) = 0 := by
    rw [←eq5, h5_1]
  have eq6 : (D1 (x2 * x9 + x3 * x8 + x4 * x7)) = (x2 * (D1 x9) + x7 * (D1 x4)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f2_1, f3_0, f3_1, f4_0, f5_1, f6_0, f6_1, f7_0, f7_1, f8_0, f8_1, f9_0, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25]
    ring
  have e6 : (x2 * (D1 x9) + x7 * (D1 x4)) = 0 := by
    rw [←eq6, h6_1]
  have eq7 : (D1 (x3 * x9 + x4 * x8)) = (x3 * (D1 x9) + x8 * (D1 x4)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f2_1, f3_0, f3_1, f4_0, f5_1, f6_0, f6_1, f7_0, f7_1, f8_0, f8_1, f9_0, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25]
    ring
  have e7 : (x3 * (D1 x9) + x8 * (D1 x4)) = 0 := by
    rw [←eq7, h7_1]
  have eq12 : (D1 (D0 (x0 * x9 + x1 * x8 + x2 * x7 + x3 * x6 + x4 * x5))) = ((D0 x0) * (D1 x9) + (D1 x4) * (D0 x5)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f2_1, f3_0, f3_1, f4_0, f5_1, f6_0, f6_1, f7_0, f7_1, f8_0, f8_1, f9_0, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25]
    ring
  have e12 : ((D0 x0) * (D1 x9) + (D1 x4) * (D0 x5)) = 0 := by
    rw [←eq12, h4_0]
    simp only [map_zero]
  have ag0 : (D0 (x0 * x5)) = (x0 * (D0 x5) + x5 * (D0 x0)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f2_1, f3_0, f3_1, f4_0, f5_1, f6_0, f6_1, f7_0, f7_1, f8_0, f8_1, f9_0, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25]
    ring
  have ne0 : (x0 * (D0 x5) + x5 * (D0 x0)) ≠ 0 := by rw [←ag0]; exact g0
  have ag1 : (D1 (x4 * x9)) = (x4 * (D1 x9) + x9 * (D1 x4)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, c1_0, f0_1, f1_0, f1_1, f2_0, f2_1, f3_0, f3_1, f4_0, f5_1, f6_0, f6_1, f7_0, f7_1, f8_0, f8_1, f9_0, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25]
    ring
  have ne1 : (x4 * (D1 x9) + x9 * (D1 x4)) ≠ 0 := by rw [←ag1]; exact g1
  have guard : (((1 : K) * (x0 * (D0 x5) + x5 * (D0 x0))) * (x4 * (D1 x9) + x9 * (D1 x4))) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero ne0) ne1)
  have law0 : (x0 * x6 + x1 * x5)=0 := by
    apply mul_left_cancel₀ guard
    rw [mul_zero]
    linear_combination ((3 : K) * x0 * x5 * x9 * (D1 x4)) * e0 +
    (x0 * x4 * x5 * (D1 x9)) * e0 +
    ((-1 : K) * x1 * x5^2 * (D1 x4)) * e3 +
    (x0^2 * x6 * (D1 x9)) * e3 +
    ((2 : K) * x1 * x5 * x9 * (D0 x0)) * e4 +
    ((-1 : K) * x0 * x6 * x9 * (D0 x0)) * e4 +
    ((-1 : K) * x0 * x1 * x9 * (D0 x5)) * e4 +
    ((-1 : K) * x0 * x5 * x9 * (D0 x0)) * e5 +
    (x0^2 * x9 * (D0 x5)) * e5 +
    (x1 * x4 * x5^2) * e12 +
    ((-1 : K) * x0 * x1 * x5 * x9) * e12
  have law1 : (x0 * x7 + x1 * x6 + x2 * x5)=0 := by
    apply mul_left_cancel₀ guard
    rw [mul_zero]
    linear_combination ((2 : K) * x1 * x5 * x9 * (D1 x4)) * e0 +
    ((3 : K) * x0 * x5 * x9 * (D1 x4)) * e1 +
    (x0 * x4 * x5 * (D1 x9)) * e1 +
    ((-1 : K) * x2 * x5^2 * (D1 x4)) * e3 +
    ((-1 : K) * x1 * x5 * x6 * (D1 x4)) * e3 +
    (x0 * x1 * x6 * (D1 x9)) * e3 +
    (x0^2 * x7 * (D1 x9)) * e3 +
    ((2 : K) * x2 * x5 * x9 * (D0 x0)) * e4 +
    ((-2 : K) * x1^2 * x9 * (D0 x5)) * e4 +
    ((-1 : K) * x0 * x7 * x9 * (D0 x0)) * e4 +
    ((-1 : K) * x0 * x2 * x9 * (D0 x5)) * e4 +
    ((2 : K) * x0 * x1 * x9 * (D0 x5)) * e5 +
    ((-1 : K) * x0 * x5 * x9 * (D0 x0)) * e6 +
    (x0^2 * x9 * (D0 x5)) * e6 +
    (x2 * x4 * x5^2) * e12 +
    (x1 * x4 * x5 * x6) * e12 +
    ((-1 : K) * x0 * x2 * x5 * x9) * e12 +
    ((-1 : K) * x0 * x1 * x6 * x9) * e12
  have law2 : (x0 * x8 + x1 * x7 + x2 * x6 + x3 * x5)=0 := by
    apply mul_left_cancel₀ guard
    rw [mul_zero]
    linear_combination ((3 : K) * x2 * x5 * x9 * (D1 x4)) * e0 +
    ((-1 : K) * x2 * x4 * x5 * (D1 x9)) * e0 +
    (x0 * x7 * x9 * (D1 x4)) * e0 +
    (x0 * x4 * x7 * (D1 x9)) * e0 +
    (x1 * x5 * x9 * (D1 x4)) * e1 +
    (x1 * x4 * x5 * (D1 x9)) * e1 +
    ((-1 : K) * x0 * x6 * x9 * (D1 x4)) * e1 +
    ((-1 : K) * x0 * x4 * x6 * (D1 x9)) * e1 +
    ((3 : K) * x0 * x5 * x9 * (D1 x4)) * e2 +
    (x0 * x4 * x5 * (D1 x9)) * e2 +
    ((-1 : K) * x3 * x5^2 * (D1 x4)) * e3 +
    ((-2 : K) * x2 * x5 * x6 * (D1 x4)) * e3 +
    ((2 : K) * x0 * x2 * x6 * (D1 x9)) * e3 +
    (x0^2 * x8 * (D1 x9)) * e3 +
    ((2 : K) * x3 * x5 * x9 * (D0 x0)) * e4 +
    ((-4 : K) * x1 * x2 * x9 * (D0 x5)) * e4 +
    ((-1 : K) * x0 * x8 * x9 * (D0 x0)) * e4 +
    ((-1 : K) * x0 * x3 * x9 * (D0 x5)) * e4 +
    ((4 : K) * x0 * x2 * x9 * (D0 x5)) * e5 +
    ((-1 : K) * x0 * x5 * x9 * (D0 x0)) * e7 +
    (x0^2 * x9 * (D0 x5)) * e7 +
    (x3 * x4 * x5^2) * e12 +
    ((2 : K) * x2 * x4 * x5 * x6) * e12 +
    ((-1 : K) * x0 * x3 * x5 * x9) * e12 +
    ((-2 : K) * x0 * x2 * x6 * x9) * e12
  have law3 : (x0 * x9 + x1 * x8 + x2 * x7 + x3 * x6 + x4 * x5)=0 := by
    apply mul_left_cancel₀ guard
    rw [mul_zero]
    linear_combination ((3 : K) * x3 * x5 * x9 * (D1 x4)) * e0 +
    ((-1 : K) * x3 * x4 * x5 * (D1 x9)) * e0 +
    (x0 * x8 * x9 * (D1 x4)) * e0 +
    (x0 * x4 * x8 * (D1 x9)) * e0 +
    ((2 : K) * x2 * x5 * x9 * (D1 x4)) * e1 +
    (x1 * x5 * x9 * (D1 x4)) * e2 +
    (x1 * x4 * x5 * (D1 x9)) * e2 +
    ((-1 : K) * x0 * x6 * x9 * (D1 x4)) * e2 +
    ((-1 : K) * x0 * x4 * x6 * (D1 x9)) * e2 +
    ((-1 : K) * x4 * x5^2 * (D1 x4)) * e3 +
    ((-2 : K) * x3 * x5 * x6 * (D1 x4)) * e3 +
    ((-1 : K) * x2 * x5 * x7 * (D1 x4)) * e3 +
    ((2 : K) * x0 * x5 * x9 * (D1 x4)) * e3 +
    (x0 * x4 * x5 * (D1 x9)) * e3 +
    ((2 : K) * x0 * x3 * x6 * (D1 x9)) * e3 +
    (x0 * x2 * x7 * (D1 x9)) * e3 +
    ((2 : K) * x4 * x5 * x9 * (D0 x0)) * e4 +
    ((-2 : K) * x2^2 * x9 * (D0 x5)) * e4 +
    ((-4 : K) * x1 * x3 * x9 * (D0 x5)) * e4 +
    ((-1 : K) * x0 * x9^2 * (D0 x0)) * e4 +
    (x0 * x4 * x9 * (D0 x5)) * e4 +
    ((4 : K) * x0 * x3 * x9 * (D0 x5)) * e5 +
    ((2 : K) * x0 * x2 * x9 * (D0 x5)) * e6 +
    (x4^2 * x5^2) * e12 +
    ((2 : K) * x3 * x4 * x5 * x6) * e12 +
    (x2 * x4 * x5 * x7) * e12 +
    ((-2 : K) * x0 * x4 * x5 * x9) * e12 +
    ((-2 : K) * x0 * x3 * x6 * x9) * e12 +
    ((-1 : K) * x0 * x2 * x7 * x9) * e12 +
    (x0^2 * x9^2) * e12
  have law4 : (x1 * x9 + x2 * x8 + x3 * x7 + x4 * x6)=0 := by
    apply mul_left_cancel₀ guard
    rw [mul_zero]
    linear_combination ((-1 : K) * x4 * x5 * x9 * (D1 x4)) * e0 +
    ((2 : K) * x4^2 * x5 * (D1 x9)) * e0 +
    (x0 * x9^2 * (D1 x4)) * e0 +
    ((3 : K) * x3 * x5 * x9 * (D1 x4)) * e1 +
    ((-1 : K) * x3 * x4 * x5 * (D1 x9)) * e1 +
    (x0 * x8 * x9 * (D1 x4)) * e1 +
    (x0 * x4 * x8 * (D1 x9)) * e1 +
    (x2 * x5 * x9 * (D1 x4)) * e2 +
    (x2 * x4 * x5 * (D1 x9)) * e2 +
    ((-1 : K) * x0 * x7 * x9 * (D1 x4)) * e2 +
    ((-1 : K) * x0 * x4 * x7 * (D1 x9)) * e2 +
    (x4 * x5 * x6 * (D1 x4)) * e3 +
    ((-2 : K) * x3 * x5 * x7 * (D1 x4)) * e3 +
    (x1 * x5 * x9 * (D1 x4)) * e3 +
    ((-2 : K) * x1 * x4 * x5 * (D1 x9)) * e3 +
    ((-1 : K) * x0 * x6 * x9 * (D1 x4)) * e3 +
    (x0 * x4 * x6 * (D1 x9)) * e3 +
    ((2 : K) * x0 * x3 * x7 * (D1 x9)) * e3 +
    ((-2 : K) * x4 * x6 * x9 * (D0 x0)) * e4 +
    ((-4 : K) * x2 * x3 * x9 * (D0 x5)) * e4 +
    ((3 : K) * x4 * x5 * x9 * (D0 x0)) * e5 +
    (x0 * x4 * x9 * (D0 x5)) * e5 +
    ((4 : K) * x0 * x3 * x9 * (D0 x5)) * e6 +
    ((-1 : K) * x4^2 * x5 * x6) * e12 +
    ((2 : K) * x3 * x4 * x5 * x7) * e12 +
    (x0 * x4 * x6 * x9) * e12 +
    ((-2 : K) * x0 * x3 * x7 * x9) * e12
  have law5 : (x2 * x9 + x3 * x8 + x4 * x7)=0 := by
    apply mul_left_cancel₀ guard
    rw [mul_zero]
    linear_combination ((-1 : K) * x4 * x5 * x9 * (D1 x4)) * e1 +
    ((2 : K) * x4^2 * x5 * (D1 x9)) * e1 +
    (x0 * x9^2 * (D1 x4)) * e1 +
    ((2 : K) * x3 * x5 * x9 * (D1 x4)) * e2 +
    (x4 * x5 * x7 * (D1 x4)) * e3 +
    ((-1 : K) * x3 * x5 * x8 * (D1 x4)) * e3 +
    (x2 * x5 * x9 * (D1 x4)) * e3 +
    ((-2 : K) * x2 * x4 * x5 * (D1 x9)) * e3 +
    ((-1 : K) * x0 * x7 * x9 * (D1 x4)) * e3 +
    (x0 * x4 * x7 * (D1 x9)) * e3 +
    (x0 * x3 * x8 * (D1 x9)) * e3 +
    ((-2 : K) * x4 * x7 * x9 * (D0 x0)) * e4 +
    ((-2 : K) * x3^2 * x9 * (D0 x5)) * e4 +
    ((3 : K) * x4 * x5 * x9 * (D0 x0)) * e6 +
    (x0 * x4 * x9 * (D0 x5)) * e6 +
    ((2 : K) * x0 * x3 * x9 * (D0 x5)) * e7 +
    ((-1 : K) * x4^2 * x5 * x7) * e12 +
    (x3 * x4 * x5 * x8) * e12 +
    (x0 * x4 * x7 * x9) * e12 +
    ((-1 : K) * x0 * x3 * x8 * x9) * e12
  have law6 : (x3 * x9 + x4 * x8)=0 := by
    apply mul_left_cancel₀ guard
    rw [mul_zero]
    linear_combination ((-1 : K) * x4 * x5 * x9 * (D1 x4)) * e2 +
    ((2 : K) * x4^2 * x5 * (D1 x9)) * e2 +
    (x0 * x9^2 * (D1 x4)) * e2 +
    (x4 * x5 * x8 * (D1 x4)) * e3 +
    (x3 * x5 * x9 * (D1 x4)) * e3 +
    ((-2 : K) * x3 * x4 * x5 * (D1 x9)) * e3 +
    ((-1 : K) * x0 * x8 * x9 * (D1 x4)) * e3 +
    (x0 * x4 * x8 * (D1 x9)) * e3 +
    ((-2 : K) * x4 * x8 * x9 * (D0 x0)) * e4 +
    ((3 : K) * x4 * x5 * x9 * (D0 x0)) * e7 +
    (x0 * x4 * x9 * (D0 x5)) * e7 +
    ((-1 : K) * x4^2 * x5 * x8) * e12 +
    (x0 * x4 * x8 * x9) * e12
  exact ⟨law0, law1, law2, law3, law4, law5, law6⟩

end Generated

#print axioms Generated.constraints
