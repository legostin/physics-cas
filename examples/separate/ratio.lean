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
    (z t k0 k1 k2 : K)
    (Dk0 : D k0=0)
    (Ek0 : E k0=0)
    (Dk1 : D k1=0)
    (Ek1 : E k1=0)
    (Dk2 : D k2=0)
    (Ek2 : E k2=0)
    (nz0 : (t) ≠ 0)
    (nz1 : (z) ≠ 0)
    (nz2 : (z * t) ≠ 0)
    (profile : Normal D E (((-2 : K) * z * t * t + z * t * k2 + (-1 : K) * z * k0 * k1 + k0 * k0) / (t)) ((z * k1 * k1 + (-2 : K) * t * t + t * k2 + (-1 : K) * k0 * k1) / (z * t))) :
    E (D ((z) / ((1 : K))) / ((z) / ((1 : K)))) = 0 ↔
      ((-4 : K) * k0 * k0 * k2)=0 ∧
      ((12 : K) * k0 * k0)=0 ∧
      ((4 : K) * k1 * k1 * k2)=0 ∧
      ((-12 : K) * k1 * k1)=0 := by
  have h0 : Gradient D E z t ((-2 : K) * z * t * t + z * t * k2 + (-1 : K) * z * k0 * k1 + k0 * k0) ((-2 : K) * t * t + t * k2 + (-1 : K) * k0 * k1) ((-4 : K) * z * t + z * k2) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dk0, Ek0, Dk1, Ek1, Dk2, Ek2] <;> ring
  have h1 : Gradient D E z t (t) ((0 : K)) ((1 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dk0, Ek0, Dk1, Ek1, Dk2, Ek2] <;> ring
  have pa := h0.div h1 nz0 (A:=((-2 : K) * t * t * t + t * t * k2 + (-1 : K) * t * k0 * k1)) (B:=((-2 : K) * z * t * t + z * k0 * k1 + (-1 : K) * k0 * k0)) (by ring) (by ring)
  have h2 : Gradient D E z t (z * k1 * k1 + (-2 : K) * t * t + t * k2 + (-1 : K) * k0 * k1) (k1 * k1) ((-4 : K) * t + k2) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dk0, Ek0, Dk1, Ek1, Dk2, Ek2] <;> ring
  have h3 : Gradient D E z t (z * t) (t) (z) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dk0, Ek0, Dk1, Ek1, Dk2, Ek2] <;> ring
  have pb := h2.div h3 nz2 (A:=((2 : K) * t * t * t + (-1 : K) * t * t * k2 + t * k0 * k1)) (B:=((-1 : K) * z * z * k1 * k1 + (-2 : K) * z * t * t + z * k0 * k1)) (by ring) (by ring)
  have chart := profile.chart pa pb
  have h4 : Gradient D E z t (z) ((1 : K)) ((0 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dk0, Ek0, Dk1, Ek1, Dk2, Ek2] <;> ring
  have h5 : Gradient D E z t ((1 : K)) ((0 : K)) ((0 : K)) := by
    constructor <;> simp only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dk0, Ek0, Dk1, Ek1, Dk2, Ek2]
  have nz3 : ((1 : K)) ≠ 0 := by norm_num
  have f0 := h4.div h5 nz3 (A:=((1 : K))) (B:=((0 : K))) (by ring) (by ring)
  obtain ⟨l0,hval0⟩ := chart.slope f0 (div_ne_zero nz1 nz3) (g:=(z * t)) (N:=((-1 : K) * z * t * k1 * k1 + (-2 : K) * t * t * t + t * k0 * k1)) (L:=((2 : K) * z * z * t * t * k1 * k1 + (-1 : K) * z * z * t * k1 * k1 * k2 + z * z * k0 * k1 * k1 * k1 + (8 : K) * z * t * t * t * t + (-4 : K) * z * t * t * t * k2 + (2 : K) * z * t * k0 * k1 * k2 + (-2 : K) * z * k0 * k0 * k1 * k1 + (2 : K) * t * t * k0 * k0 + (-1 : K) * t * k0 * k0 * k2 + k0 * k0 * k0 * k1)) (by ring) (by ring)
  have h6 : Gradient D E z t ((-1 : K) * z * t * k1 * k1 + (-2 : K) * t * t * t + t * k0 * k1) ((-1 : K) * t * k1 * k1) ((-1 : K) * z * k1 * k1 + (-6 : K) * t * t + k0 * k1) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dk0, Ek0, Dk1, Ek1, Dk2, Ek2] <;> ring
  have h7 : Gradient D E z t ((2 : K) * z * z * t * t * k1 * k1 + (-1 : K) * z * z * t * k1 * k1 * k2 + z * z * k0 * k1 * k1 * k1 + (8 : K) * z * t * t * t * t + (-4 : K) * z * t * t * t * k2 + (2 : K) * z * t * k0 * k1 * k2 + (-2 : K) * z * k0 * k0 * k1 * k1 + (2 : K) * t * t * k0 * k0 + (-1 : K) * t * k0 * k0 * k2 + k0 * k0 * k0 * k1) ((4 : K) * z * t * t * k1 * k1 + (-2 : K) * z * t * k1 * k1 * k2 + (2 : K) * z * k0 * k1 * k1 * k1 + (8 : K) * t * t * t * t + (-4 : K) * t * t * t * k2 + (2 : K) * t * k0 * k1 * k2 + (-2 : K) * k0 * k0 * k1 * k1) ((4 : K) * z * z * t * k1 * k1 + (-1 : K) * z * z * k1 * k1 * k2 + (32 : K) * z * t * t * t + (-12 : K) * z * t * t * k2 + (2 : K) * z * k0 * k1 * k2 + (4 : K) * t * k0 * k0 + (-1 : K) * k0 * k0 * k2) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dk0, Ek0, Dk1, Ek1, Dk2, Ek2] <;> ring
  have mt0 := h6.div h7 l0 (A:=((2 : K) * z * z * t * t * t * k1 * k1 * k1 * k1 + (-1 : K) * z * z * t * t * k1 * k1 * k1 * k1 * k2 + z * z * t * k0 * k1 * k1 * k1 * k1 * k1 + (8 : K) * z * t * t * t * t * t * k1 * k1 + (-4 : K) * z * t * t * t * t * k1 * k1 * k2 + (2 : K) * z * t * t * k0 * k1 * k1 * k1 * k2 + (-2 : K) * z * t * k0 * k0 * k1 * k1 * k1 * k1 + (16 : K) * t * t * t * t * t * t * t + (-8 : K) * t * t * t * t * t * t * k2 + (-8 : K) * t * t * t * t * t * k0 * k1 + (8 : K) * t * t * t * t * k0 * k1 * k2 + (-6 : K) * t * t * t * k0 * k0 * k1 * k1 + (-1 : K) * t * t * k0 * k0 * k1 * k1 * k2 + t * k0 * k0 * k0 * k1 * k1 * k1)) (B:=((2 : K) * z * z * z * t * t * k1 * k1 * k1 * k1 + (-1 : K) * z * z * z * k0 * k1 * k1 * k1 * k1 * k1 + (20 : K) * z * z * t * t * t * t * k1 * k1 + (-4 : K) * z * z * t * t * t * k1 * k1 * k2 + (-8 : K) * z * z * t * t * k0 * k1 * k1 * k1 + (3 : K) * z * z * k0 * k0 * k1 * k1 * k1 * k1 + (16 : K) * z * t * t * t * t * t * t + (-24 : K) * z * t * t * t * t * k0 * k1 + (14 : K) * z * t * t * k0 * k0 * k1 * k1 + (-3 : K) * z * k0 * k0 * k0 * k1 * k1 * k1 + (-4 : K) * t * t * t * t * k0 * k0 + (4 : K) * t * t * t * k0 * k0 * k2 + (-8 : K) * t * t * k0 * k0 * k0 * k1 + k0 * k0 * k0 * k0 * k1 * k1)) (by ring) (by ring)
  have r0 := chart.response mt0 hval0 (g:=((2 : K) * t * t + (-1 : K) * t * k2 + k0 * k1)) (N:=((-12 : K) * z * z * t * t * t * t * t * k1 * k1 + (4 : K) * z * z * t * t * t * t * k1 * k1 * k2 + (12 : K) * t * t * t * t * t * k0 * k0 + (-4 : K) * t * t * t * t * k0 * k0 * k2)) (L:=((2 : K) * z * z * z * z * t * t * k1 * k1 * k1 * k1 + (-1 : K) * z * z * z * z * t * k1 * k1 * k1 * k1 * k2 + z * z * z * z * k0 * k1 * k1 * k1 * k1 * k1 + (16 : K) * z * z * z * t * t * t * t * k1 * k1 + (-8 : K) * z * z * z * t * t * t * k1 * k1 * k2 + (4 : K) * z * z * z * t * k0 * k1 * k1 * k1 * k2 + (-4 : K) * z * z * z * k0 * k0 * k1 * k1 * k1 * k1 + (32 : K) * z * z * t * t * t * t * t * t + (-16 : K) * z * z * t * t * t * t * t * k2 + (-16 : K) * z * z * t * t * t * t * k0 * k1 + (16 : K) * z * z * t * t * t * k0 * k1 * k2 + (-4 : K) * z * z * t * t * k0 * k0 * k1 * k1 + (-6 : K) * z * z * t * k0 * k0 * k1 * k1 * k2 + (6 : K) * z * z * k0 * k0 * k0 * k1 * k1 * k1 + (16 : K) * z * t * t * t * t * k0 * k0 + (-8 : K) * z * t * t * t * k0 * k0 * k2 + (4 : K) * z * t * k0 * k0 * k0 * k1 * k2 + (-4 : K) * z * k0 * k0 * k0 * k0 * k1 * k1 + (2 : K) * t * t * k0 * k0 * k0 * k0 + (-1 : K) * t * k0 * k0 * k0 * k0 * k2 + k0 * k0 * k0 * k0 * k0 * k1)) (by ring) (by ring)
  have wgt0 := r0.clear (g:=((1 : K))) (M:=((2 : K) * z * z * z * z * t * t * k1 * k1 * k1 * k1 + (-1 : K) * z * z * z * z * t * k1 * k1 * k1 * k1 * k2 + z * z * z * z * k0 * k1 * k1 * k1 * k1 * k1 + (16 : K) * z * z * z * t * t * t * t * k1 * k1 + (-8 : K) * z * z * z * t * t * t * k1 * k1 * k2 + (4 : K) * z * z * z * t * k0 * k1 * k1 * k1 * k2 + (-4 : K) * z * z * z * k0 * k0 * k1 * k1 * k1 * k1 + (32 : K) * z * z * t * t * t * t * t * t + (-16 : K) * z * z * t * t * t * t * t * k2 + (-16 : K) * z * z * t * t * t * t * k0 * k1 + (16 : K) * z * z * t * t * t * k0 * k1 * k2 + (-4 : K) * z * z * t * t * k0 * k0 * k1 * k1 + (-6 : K) * z * z * t * k0 * k0 * k1 * k1 * k2 + (6 : K) * z * z * k0 * k0 * k0 * k1 * k1 * k1 + (16 : K) * z * t * t * t * t * k0 * k0 + (-8 : K) * z * t * t * t * k0 * k0 * k2 + (4 : K) * z * t * k0 * k0 * k0 * k1 * k2 + (-4 : K) * z * k0 * k0 * k0 * k0 * k1 * k1 + (2 : K) * t * t * k0 * k0 * k0 * k0 + (-1 : K) * t * k0 * k0 * k0 * k0 * k2 + k0 * k0 * k0 * k0 * k0 * k1)) (R:=((-12 : K) * z * z * t * t * t * t * t * k1 * k1 + (4 : K) * z * z * t * t * t * t * k1 * k1 * k2 + (12 : K) * t * t * t * t * t * k0 * k0 + (-4 : K) * t * t * t * t * k0 * k0 * k2)) (by ring) (by ring)
  let tab : List (List K) := [[(0 : K), (0 : K), (0 : K), (0 : K), ((-4 : K) * k0 * k0 * k2), ((12 : K) * k0 * k0)], [], [(0 : K), (0 : K), (0 : K), (0 : K), ((4 : K) * k1 * k1 * k2), ((-12 : K) * k1 * k1)]]
  have flat : still D E tab := by
    simp [tab, still, frozen, dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dk0, Ek0, Dk1, Ek1, Dk2, Ek2]
  have answer := chart.check r0.nz wgt0 tab (by simp only [tab,grid,List.map_cons,List.map_nil,val]; ring) flat
  simpa [tab, and_assoc] using answer

end Generated

#print axioms Generated.constraints
#print axioms Cross.Separate.criterion
