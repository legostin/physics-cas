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
    (x0 x1 : K)
    (f1_0 : D0 x1=0)
    (h1_0 : D0 ((1/3 : K) * x0 * x1 + (1 : K)) = 0)
    (g0 : (D0 ((1/2 : K) * x0 * x0)) ≠ 0) :
    ((1/3 : K) * x0 * x1)=0 := by
  have eq0 : (D0 ((1/3 : K) * x0 * x1 + (1 : K))) = ((1/3 : K) * x1 * (D0 x0)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, f1_0]
    ring
  have e0 : ((1/3 : K) * x1 * (D0 x0)) = 0 := by
    rw [←eq0, h1_0]
  have ag0 : (D0 ((1/2 : K) * x0 * x0)) = (x0 * (D0 x0)) := by
    apply sub_eq_zero.mp
    simp (config := { failIfUnchanged := false }) only [dprod, map_add, map_sub, map_neg, map_zero, dn, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero, f1_0]
    ring
  have ne0 : (x0 * (D0 x0)) ≠ 0 := by rw [←ag0]; exact g0
  have guard : ((1 : K) * (x0 * (D0 x0))) ≠ 0 := (mul_ne_zero one_ne_zero ne0)
  have law0 : ((1/3 : K) * x0 * x1)=0 := by
    apply mul_left_cancel₀ guard
    rw [mul_zero]
    linear_combination (x0^2) * e0
  exact law0

end Generated

#print axioms Generated.constraints
