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
    (z t k0 : K)
    (Dk0 : D k0=0)
    (Ek0 : E k0=0)
    (nz0 : (t) ≠ 0)
    (nz1 : (z) ≠ 0)
    (nz2 : (z * t) ≠ 0)
    (profile : Normal D E (((-2 : K) * z * t + z * k0) / ((1 : K))) (((-2 : K) * t + k0) / (z))) :
    E (D ((z) / ((1 : K))) / ((z) / ((1 : K)))) = 0 ↔
      True := by
  have h0 : Gradient D E z t ((-2 : K) * z * t + z * k0) ((-2 : K) * t + k0) ((-2 : K) * z) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dk0, Ek0] <;> ring
  have h1 : Gradient D E z t ((1 : K)) ((0 : K)) ((0 : K)) := by
    constructor <;> simp only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dk0, Ek0]
  have nz3 : ((1 : K)) ≠ 0 := by norm_num
  have pa := h0.div h1 nz3 (A:=((-2 : K) * t + k0)) (B:=((-2 : K) * z)) (by ring) (by ring)
  have h2 : Gradient D E z t ((-2 : K) * t + k0) ((0 : K)) ((-2 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dk0, Ek0] <;> ring
  have h3 : Gradient D E z t (z) ((1 : K)) ((0 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dk0, Ek0] <;> ring
  have pb := h2.div h3 nz1 (A:=((2 : K) * t + (-1 : K) * k0)) (B:=((-2 : K) * z)) (by ring) (by ring)
  have chart := profile.chart pa pb
  have f0 := h3.div h1 nz3 (A:=((1 : K))) (B:=((0 : K))) (by ring) (by ring)
  obtain ⟨l0,hval0⟩ := chart.slope f0 (div_ne_zero nz1 nz3) (g:=((2 : K) * z)) (N:=((-1 : K))) (L:=((4 : K) * z * t + (-2 : K) * z * k0)) (by ring) (by ring)
  have h4 : Gradient D E z t ((-1 : K)) ((0 : K)) ((0 : K)) := by
    constructor <;> simp only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dk0, Ek0]
  have h5 : Gradient D E z t ((4 : K) * z * t + (-2 : K) * z * k0) ((4 : K) * t + (-2 : K) * k0) ((4 : K) * z) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dk0, Ek0] <;> ring
  have mt0 := h4.div h5 l0 (A:=((4 : K) * t + (-2 : K) * k0)) (B:=((4 : K) * z)) (by ring) (by ring)
  have r0 := chart.response mt0 hval0 (g:=((16 : K) * z * z * t * t + (-16 : K) * z * z * t * k0 + (4 : K) * z * z * k0 * k0)) (N:=((0 : K))) (L:=((1 : K))) (by ring) (by ring)
  have wgt0 := r0.clear (g:=((1 : K))) (M:=((1 : K))) (R:=((0 : K))) (by ring) (by ring)
  let tab : List (List K) := []
  have flat : still D E tab := by
    simp [tab, still, frozen, dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dk0, Ek0]
  have answer := chart.check r0.nz wgt0 tab (by change _ = (0:K); ring) flat
  simpa [tab, and_assoc] using answer

end Generated

#print axioms Generated.constraints
#print axioms Cross.Separate.criterion
