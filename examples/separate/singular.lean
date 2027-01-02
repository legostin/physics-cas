import PhysicsCAS.Separate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
namespace Generated
open Cross Cross.Separate

theorem constraints {K : Type} [Field K] [CharZero K]
    (D E : Op K)
    (z t : K)
    (profile : Normal D E ((z + t) / ((1 : K))) ((z * z + (2 : K) * z * t + t * t) / ((1 : K)))) :
    False := by
  have h0 : Gradient D E z t (z + t) ((1 : K)) ((1 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero] <;> ring
  have h1 : Gradient D E z t ((1 : K)) ((0 : K)) ((0 : K)) := by
    constructor <;> simp only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero]
  have nz0 : ((1 : K)) ≠ 0 := by norm_num
  have pa := h0.div h1 nz0 (A:=((1 : K))) (B:=((1 : K))) (by ring) (by ring)
  have h2 : Gradient D E z t (z * z + (2 : K) * z * t + t * t) ((2 : K) * z + (2 : K) * t) ((2 : K) * z + (2 : K) * t) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero] <;> ring
  have pb := h2.div h1 nz0 (A:=((2 : K) * z + (2 : K) * t)) (B:=((2 : K) * z + (2 : K) * t)) (by ring) (by ring)
  have chart := profile.chart pa pb
  exact chart.jac (by ring)

end Generated

#print axioms Generated.constraints
#print axioms Cross.Separate.criterion
