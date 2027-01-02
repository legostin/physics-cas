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
    (profile : Normal D E ((z) / ((1 : K))) ((t) / ((1 : K)))) :
    E (D ((z + t + (-2 : K) * k0) / ((1 : K))) / (1:K)) = 0 ↔
      True := by
  have h0 : Gradient D E z t (z) ((1 : K)) ((0 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dk0, Ek0] <;> ring
  have h1 : Gradient D E z t ((1 : K)) ((0 : K)) ((0 : K)) := by
    constructor <;> simp only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dk0, Ek0]
  have nz0 : ((1 : K)) ≠ 0 := by norm_num
  have pa := h0.div h1 nz0 (A:=((1 : K))) (B:=((0 : K))) (by ring) (by ring)
  have h2 : Gradient D E z t (t) ((0 : K)) ((1 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dk0, Ek0] <;> ring
  have pb := h2.div h1 nz0 (A:=((0 : K))) (B:=((1 : K))) (by ring) (by ring)
  have chart := profile.chart pa pb
  have h3 : Gradient D E z t (z + t + (-2 : K) * k0) ((1 : K)) ((1 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dk0, Ek0] <;> ring
  have f0 := h3.div h1 nz0 (A:=((1 : K))) (B:=((1 : K))) (by ring) (by ring)
  obtain ⟨l0,hval0⟩ := chart.slope f0 (one_ne_zero : (1:K) ≠ 0) (g:=((1 : K))) (N:=((1 : K))) (L:=((1 : K))) (by ring) (by ring)
  have mt0 := h1.div h1 l0 (A:=((0 : K))) (B:=((0 : K))) (by ring) (by ring)
  have r0 := chart.response mt0 hval0 (g:=((1 : K))) (N:=((0 : K))) (L:=((1 : K))) (by ring) (by ring)
  have wgt0 := r0.clear (g:=((1 : K))) (M:=((1 : K))) (R:=((0 : K))) (by ring) (by ring)
  let tab : List (List K) := []
  have flat : still D E tab := by
    simp [tab, still, frozen, dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dk0, Ek0]
  have answer := chart.check r0.nz wgt0 tab (by change _ = (0:K); ring) flat
  simpa [tab, and_assoc] using answer

end Generated

#print axioms Generated.constraints
#print axioms Cross.Separate.criterion
