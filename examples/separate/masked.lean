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
    (z t w0 w1 : K)
    (Dw0 : D w0=0)
    (Ew0 : E w0=0)
    (Dw1 : D w1=0)
    (Ew1 : E w1=0)
    (nz0 : (z) ≠ 0)
    (nz1 : (z * z * z + (-1 : K) * z * t * t) ≠ 0)
    (profile : Normal D E ((z + t) / ((1 : K))) ((z + (-1 : K) * t) / ((1 : K)))) :
    E (w0 * (D ((z * z * z + (-1 : K) * z * t * t) / ((1 : K))) / ((z * z * z + (-1 : K) * z * t * t) / ((1 : K)))) + w1 * (D ((z) / ((1 : K))) / ((z) / ((1 : K))))) = 0 ↔
      (w0 * ((1 : K)) + w1 * ((1 : K)))=0 := by
  have h0 : Gradient D E z t (z + t) ((1 : K)) ((1 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dw0, Ew0, Dw1, Ew1] <;> ring
  have h1 : Gradient D E z t ((1 : K)) ((0 : K)) ((0 : K)) := by
    constructor <;> simp only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dw0, Ew0, Dw1, Ew1]
  have nz2 : ((1 : K)) ≠ 0 := by norm_num
  have pa := h0.div h1 nz2 (A:=((1 : K))) (B:=((1 : K))) (by ring) (by ring)
  have h2 : Gradient D E z t (z + (-1 : K) * t) ((1 : K)) ((-1 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dw0, Ew0, Dw1, Ew1] <;> ring
  have pb := h2.div h1 nz2 (A:=((1 : K))) (B:=((-1 : K))) (by ring) (by ring)
  have chart := profile.chart pa pb
  have h3 : Gradient D E z t (z * z * z + (-1 : K) * z * t * t) ((3 : K) * z * z + (-1 : K) * t * t) ((-2 : K) * z * t) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dw0, Ew0, Dw1, Ew1] <;> ring
  have f0 := h3.div h1 nz2 (A:=((3 : K) * z * z + (-1 : K) * t * t)) (B:=((-2 : K) * z * t)) (by ring) (by ring)
  obtain ⟨l0,hval0⟩ := chart.slope f0 (div_ne_zero nz1 nz2) (g:=((-1 : K) * z + t)) (N:=((3 : K) * z + t)) (L:=((2 : K) * z * z + (2 : K) * z * t)) (by ring) (by ring)
  have h4 : Gradient D E z t ((3 : K) * z + t) ((3 : K)) ((1 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dw0, Ew0, Dw1, Ew1] <;> ring
  have h5 : Gradient D E z t ((2 : K) * z * z + (2 : K) * z * t) ((4 : K) * z + (2 : K) * t) ((2 : K) * z) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dw0, Ew0, Dw1, Ew1] <;> ring
  have mt0 := h4.div h5 l0 (A:=((-6 : K) * z * z + (-4 : K) * z * t + (-2 : K) * t * t)) (B:=((-4 : K) * z * z)) (by ring) (by ring)
  have r0 := chart.response mt0 hval0 (g:=((2 : K) * z * z + (4 : K) * z * t + (2 : K) * t * t)) (N:=((1 : K))) (L:=((2 : K) * z * z)) (by ring) (by ring)
  have wgt0 := r0.clear (g:=((1 : K))) (M:=((2 : K) * z * z)) (R:=((1 : K))) (by ring) (by ring)
  have t0 := times wgt0 Ew0
  have h6 : Gradient D E z t (z) ((1 : K)) ((0 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dw0, Ew0, Dw1, Ew1] <;> ring
  have f1 := h6.div h1 nz2 (A:=((1 : K))) (B:=((0 : K))) (by ring) (by ring)
  obtain ⟨l1,hval1⟩ := chart.slope f1 (div_ne_zero nz0 nz2) (g:=((-1 : K))) (N:=((1 : K))) (L:=((2 : K) * z)) (by ring) (by ring)
  have h7 : Gradient D E z t ((2 : K) * z) ((2 : K)) ((0 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dw0, Ew0, Dw1, Ew1] <;> ring
  have mt1 := h1.div h7 l1 (A:=((-2 : K))) (B:=((0 : K))) (by ring) (by ring)
  have r1 := chart.response mt1 hval1 (g:=((2 : K))) (N:=((1 : K))) (L:=((2 : K) * z * z)) (by ring) (by ring)
  have wgt1 := r1.clear (g:=((1 : K))) (M:=((2 : K) * z * z)) (R:=((1 : K))) (by ring) (by ring)
  have t1 := times wgt1 Ew1
  have m1 := plus t0 t1 rfl
  have bot : ((2 : K) * z * z) ≠ 0 := by
    have s := (mul_ne_zero r0.nz r1.nz)
    rw [show ((2 : K) * z * z) * ((2 : K) * z * z)=((2 : K) * z * z)*((2 : K) * z * z) by ring] at s
    exact (mul_ne_zero_iff.mp s).1
  let tab : List (List K) := [[(w0 * ((1 : K)) + w1 * ((1 : K)))]]
  have flat : still D E tab := by
    simp [tab, still, frozen, dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dw0, Ew0, Dw1, Ew1]
  have answer := chart.check bot m1 tab (by simp only [tab,grid,List.map_cons,List.map_nil,val]; ring) flat
  simpa [tab, and_assoc] using answer

end Generated

#print axioms Generated.constraints
#print axioms Cross.Separate.criterion
