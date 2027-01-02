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
    (D0 : Op K)
    (x0 : K)
    (h0_0 : D0 (x0 * x0 * x0) = 0)
    (g0 : (D0 (x0)) ≠ 0) :
    ((1 : K))=0 := by
  have eq0 : (D0 (x0 * x0 * x0)) = ((3 : K) * x0^2 * (D0 x0)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero]
    ring
  have e0 : ((3 : K) * x0^2 * (D0 x0)) = 0 := by
    rw [←eq0, h0_0]
  have eq1 : (D0 (D0 (x0 * x0 * x0))) = ((3 : K) * x0^2 * (D0 (D0 x0)) + (6 : K) * x0 * (D0 x0)^2) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero]
    ring
  have e1 : ((3 : K) * x0^2 * (D0 (D0 x0)) + (6 : K) * x0 * (D0 x0)^2) = 0 := by
    rw [←eq1, h0_0]
    simp only [map_zero]
  have eq2 : (D0 (D0 (D0 (x0 * x0 * x0)))) = ((3 : K) * x0^2 * (D0 (D0 (D0 x0))) + (18 : K) * x0 * (D0 x0) * (D0 (D0 x0)) + (6 : K) * (D0 x0)^3) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero]
    ring
  have e2 : ((3 : K) * x0^2 * (D0 (D0 (D0 x0))) + (18 : K) * x0 * (D0 x0) * (D0 (D0 x0)) + (6 : K) * (D0 x0)^3) = 0 := by
    rw [←eq2, h0_0]
    simp only [map_zero]
  have ag0 : (D0 (x0)) = ((D0 x0)) := by
    ring
  have ne0 : ((D0 x0)) ≠ 0 := by rw [←ag0]; exact g0
  have guard : ((1 : K) * ((D0 x0))) ≠ 0 := (mul_ne_zero one_ne_zero ne0)
  have guardPower : ((1 : K) * ((D0 x0)))^5 ≠ 0 := pow_ne_zero _ guard
  have law0 : ((1 : K))=0 := by
    apply mul_left_cancel₀ guardPower
    rw [mul_zero]
    linear_combination ((1/30 : K) * (D0 x0) * (D0 (D0 (D0 x0)))) * e0 +
    ((-3/5 : K) * (D0 x0) * (D0 (D0 x0))) * e1 +
    ((-1/10 : K) * x0 * (D0 (D0 (D0 x0)))) * e1 +
    ((1/6 : K) * (D0 x0)^2) * e2 +
    ((1/10 : K) * x0 * (D0 (D0 x0))) * e2
  exact law0

end Generated

#print axioms Generated.constraints
