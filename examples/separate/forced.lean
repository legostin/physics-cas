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
    (nz0 : ((9 : K) * z * t + (-4 : K)) ≠ 0)
    (profile : Normal D E ((z) / ((1 : K))) ((t) / ((1 : K)))) :
    E (D (((9 : K) * z + (9 : K) * t + (-12 : K)) / ((9 : K) * z * t + (-4 : K))) / (1:K)) = 0 ↔
      ((-432 : K))=0 ∧
      ((648 : K))=0 ∧
      ((648 : K))=0 ∧
      ((-972 : K))=0 := by
  have h0 : Gradient D E z t (z) ((1 : K)) ((0 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero] <;> ring
  have h1 : Gradient D E z t ((1 : K)) ((0 : K)) ((0 : K)) := by
    constructor <;> simp only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero]
  have nz1 : ((1 : K)) ≠ 0 := by norm_num
  have pa := h0.div h1 nz1 (A:=((1 : K))) (B:=((0 : K))) (by ring) (by ring)
  have h2 : Gradient D E z t (t) ((0 : K)) ((1 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero] <;> ring
  have pb := h2.div h1 nz1 (A:=((0 : K))) (B:=((1 : K))) (by ring) (by ring)
  have chart := profile.chart pa pb
  have h3 : Gradient D E z t ((9 : K) * z + (9 : K) * t + (-12 : K)) ((9 : K)) ((9 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero] <;> ring
  have h4 : Gradient D E z t ((9 : K) * z * t + (-4 : K)) ((9 : K) * t) ((9 : K) * z) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero] <;> ring
  have f0 := h3.div h4 nz0 (A:=((-81 : K) * t * t + (108 : K) * t + (-36 : K))) (B:=((-81 : K) * z * z + (108 : K) * z + (-36 : K))) (by ring) (by ring)
  obtain ⟨l0,hval0⟩ := chart.slope f0 (one_ne_zero : (1:K) ≠ 0) (g:=((1 : K))) (N:=((-81 : K) * t * t + (108 : K) * t + (-36 : K))) (L:=((81 : K) * z * z * t * t + (-72 : K) * z * t + (16 : K))) (by ring) (by ring)
  have h5 : Gradient D E z t ((-81 : K) * t * t + (108 : K) * t + (-36 : K)) ((0 : K)) ((-162 : K) * t + (108 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero] <;> ring
  have h6 : Gradient D E z t ((81 : K) * z * z * t * t + (-72 : K) * z * t + (16 : K)) ((162 : K) * z * t * t + (-72 : K) * t) ((162 : K) * z * z * t + (-72 : K) * z) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero] <;> ring
  have mt0 := h5.div h6 l0 (A:=((13122 : K) * z * t * t * t * t + (-17496 : K) * z * t * t * t + (5832 : K) * z * t * t + (-5832 : K) * t * t * t + (7776 : K) * t * t + (-2592 : K) * t)) (B:=((-8748 : K) * z * z * t * t + (5832 : K) * z * z * t + (5832 : K) * z * t * t + (-2592 : K) * z + (-2592 : K) * t + (1728 : K))) (by ring) (by ring)
  have r0 := chart.response mt0 hval0 (g:=((9 : K) * z * t + (-4 : K))) (N:=((-972 : K) * z * t + (648 : K) * z + (648 : K) * t + (-432 : K))) (L:=((729 : K) * z * z * z * t * t * t + (-972 : K) * z * z * t * t + (432 : K) * z * t + (-64 : K))) (by ring) (by ring)
  have wgt0 := r0.clear (g:=((1 : K))) (M:=((729 : K) * z * z * z * t * t * t + (-972 : K) * z * z * t * t + (432 : K) * z * t + (-64 : K))) (R:=((-972 : K) * z * t + (648 : K) * z + (648 : K) * t + (-432 : K))) (by ring) (by ring)
  let tab : List (List K) := [[((-432 : K)), ((648 : K))], [((648 : K)), ((-972 : K))]]
  have flat : still D E tab := by
    simp [tab, still, frozen, dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero]
  have answer := chart.check r0.nz wgt0 tab (by simp only [tab,grid,List.map_cons,List.map_nil,val]; ring) flat
  simpa [tab, and_assoc] using answer

end Generated

#print axioms Generated.constraints
#print axioms Cross.Separate.criterion
