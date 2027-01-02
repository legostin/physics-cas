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
    (nz0 : (t) ≠ 0)
    (nz1 : (z) ≠ 0)
    (nz2 : (z * t) ≠ 0)
    (nz3 : ((4 : K) * t) ≠ 0)
    (nz4 : ((2 : K) * z * t) ≠ 0)
    (profile : Normal D E (((-8 : K) * z * t * t + (-6 : K) * z + (9 : K)) / ((4 : K) * t)) (((2 : K) * z + (-4 : K) * t * t + (-3 : K)) / ((2 : K) * z * t))) :
    E (D ((z) / ((1 : K))) / ((z) / ((1 : K)))) = 0 ↔
      ((13824 : K))=0 ∧
      ((-6144 : K))=0 := by
  have h0 : Gradient D E z t ((-8 : K) * z * t * t + (-6 : K) * z + (9 : K)) ((-8 : K) * t * t + (-6 : K)) ((-16 : K) * z * t) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero] <;> ring
  have h1 : Gradient D E z t ((4 : K) * t) ((0 : K)) ((4 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero] <;> ring
  have pa := h0.div h1 nz3 (A:=((-32 : K) * t * t * t + (-24 : K) * t)) (B:=((-32 : K) * z * t * t + (24 : K) * z + (-36 : K))) (by ring) (by ring)
  have h2 : Gradient D E z t ((2 : K) * z + (-4 : K) * t * t + (-3 : K)) ((2 : K)) ((-8 : K) * t) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero] <;> ring
  have h3 : Gradient D E z t ((2 : K) * z * t) ((2 : K) * t) ((2 : K) * z) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero] <;> ring
  have pb := h2.div h3 nz4 (A:=((8 : K) * t * t * t + (6 : K) * t)) (B:=((-4 : K) * z * z + (-8 : K) * z * t * t + (6 : K) * z)) (by ring) (by ring)
  have chart := profile.chart pa pb
  have h4 : Gradient D E z t (z) ((1 : K)) ((0 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero] <;> ring
  have h5 : Gradient D E z t ((1 : K)) ((0 : K)) ((0 : K)) := by
    constructor <;> simp only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero]
  have nz5 : ((1 : K)) ≠ 0 := by norm_num
  have f0 := h4.div h5 nz5 (A:=((1 : K))) (B:=((0 : K))) (by ring) (by ring)
  obtain ⟨l0,hval0⟩ := chart.slope f0 (div_ne_zero nz1 nz5) (g:=((8 : K) * z * t)) (N:=((-8 : K) * z * t + (-16 : K) * t * t * t + (12 : K) * t)) (L:=((16 : K) * z * z * t * t + (12 : K) * z * z + (64 : K) * z * t * t * t * t + (-36 : K) * z + (36 : K) * t * t + (27 : K))) (by ring) (by ring)
  have h6 : Gradient D E z t ((-8 : K) * z * t + (-16 : K) * t * t * t + (12 : K) * t) ((-8 : K) * t) ((-8 : K) * z + (-48 : K) * t * t + (12 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero] <;> ring
  have h7 : Gradient D E z t ((16 : K) * z * z * t * t + (12 : K) * z * z + (64 : K) * z * t * t * t * t + (-36 : K) * z + (36 : K) * t * t + (27 : K)) ((32 : K) * z * t * t + (24 : K) * z + (64 : K) * t * t * t * t + (-36 : K)) ((32 : K) * z * z * t + (256 : K) * z * t * t * t + (72 : K) * t) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero] <;> ring
  have mt0 := h6.div h7 l0 (A:=((128 : K) * z * z * t * t * t + (96 : K) * z * z * t + (512 : K) * z * t * t * t * t * t + (-288 : K) * z * t + (1024 : K) * t * t * t * t * t * t * t + (-768 : K) * t * t * t * t * t + (-864 : K) * t * t * t + (216 : K) * t)) (B:=((128 : K) * z * z * z * t * t + (-96 : K) * z * z * z + (1280 : K) * z * z * t * t * t * t + (-768 : K) * z * z * t * t + (432 : K) * z * z + (1024 : K) * z * t * t * t * t * t * t + (-2304 : K) * z * t * t * t * t + (2016 : K) * z * t * t + (-648 : K) * z + (-576 : K) * t * t * t * t + (-1728 : K) * t * t + (324 : K))) (by ring) (by ring)
  have r0 := chart.response mt0 hval0 (g:=((4 : K) * t * t + (3 : K))) (N:=((-6144 : K) * z * z * t * t * t * t * t + (13824 : K) * t * t * t * t * t)) (L:=((64 : K) * z * z * z * z * t * t + (48 : K) * z * z * z * z + (512 : K) * z * z * z * t * t * t * t + (-288 : K) * z * z * z + (1024 : K) * z * z * t * t * t * t * t * t + (-768 : K) * z * z * t * t * t * t + (-288 : K) * z * z * t * t + (648 : K) * z * z + (1152 : K) * z * t * t * t * t + (-648 : K) * z + (324 : K) * t * t + (243 : K))) (by ring) (by ring)
  have wgt0 := r0.clear (g:=((1 : K))) (M:=((64 : K) * z * z * z * z * t * t + (48 : K) * z * z * z * z + (512 : K) * z * z * z * t * t * t * t + (-288 : K) * z * z * z + (1024 : K) * z * z * t * t * t * t * t * t + (-768 : K) * z * z * t * t * t * t + (-288 : K) * z * z * t * t + (648 : K) * z * z + (1152 : K) * z * t * t * t * t + (-648 : K) * z + (324 : K) * t * t + (243 : K))) (R:=((-6144 : K) * z * z * t * t * t * t * t + (13824 : K) * t * t * t * t * t)) (by ring) (by ring)
  let tab : List (List K) := [[(0 : K), (0 : K), (0 : K), (0 : K), (0 : K), ((13824 : K))], [], [(0 : K), (0 : K), (0 : K), (0 : K), (0 : K), ((-6144 : K))]]
  have flat : still D E tab := by
    simp [tab, still, frozen, dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero]
  have answer := chart.check r0.nz wgt0 tab (by simp only [tab,grid,List.map_cons,List.map_nil,val]; ring) flat
  simpa [tab, and_assoc] using answer

end Generated

#print axioms Generated.constraints
#print axioms Cross.Separate.criterion
