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
    (z t w0 w1 w2 w3 w4 : K)
    (Dw0 : D w0=0)
    (Ew0 : E w0=0)
    (Dw1 : D w1=0)
    (Ew1 : E w1=0)
    (Dw2 : D w2=0)
    (Ew2 : E w2=0)
    (Dw3 : D w3=0)
    (Ew3 : E w3=0)
    (Dw4 : D w4=0)
    (Ew4 : E w4=0)
    (profile : Normal D E ((z + t) / ((1 : K))) ((z + (-1 : K) * t) / ((1 : K)))) :
    E (w0 * (D ((z) / ((1 : K))) / (1:K)) + w1 * (D ((t) / ((1 : K))) / (1:K)) + w2 * (D ((z * z) / ((1 : K))) / (1:K)) + w3 * (D ((z * t) / ((1 : K))) / (1:K)) + w4 * (D ((t * t) / ((1 : K))) / (1:K))) = 0 ↔
      (w0 * ((0 : K)) + w1 * ((0 : K)) + w2 * ((-1 : K)) + w3 * ((0 : K)) + w4 * ((1 : K)))=0 := by
  have h0 : Gradient D E z t (z + t) ((1 : K)) ((1 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dw0, Ew0, Dw1, Ew1, Dw2, Ew2, Dw3, Ew3, Dw4, Ew4] <;> ring
  have h1 : Gradient D E z t ((1 : K)) ((0 : K)) ((0 : K)) := by
    constructor <;> simp only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dw0, Ew0, Dw1, Ew1, Dw2, Ew2, Dw3, Ew3, Dw4, Ew4]
  have nz0 : ((1 : K)) ≠ 0 := by norm_num
  have pa := h0.div h1 nz0 (A:=((1 : K))) (B:=((1 : K))) (by ring) (by ring)
  have h2 : Gradient D E z t (z + (-1 : K) * t) ((1 : K)) ((-1 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dw0, Ew0, Dw1, Ew1, Dw2, Ew2, Dw3, Ew3, Dw4, Ew4] <;> ring
  have pb := h2.div h1 nz0 (A:=((1 : K))) (B:=((-1 : K))) (by ring) (by ring)
  have chart := profile.chart pa pb
  have h3 : Gradient D E z t (z) ((1 : K)) ((0 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dw0, Ew0, Dw1, Ew1, Dw2, Ew2, Dw3, Ew3, Dw4, Ew4] <;> ring
  have f0 := h3.div h1 nz0 (A:=((1 : K))) (B:=((0 : K))) (by ring) (by ring)
  obtain ⟨l0,hval0⟩ := chart.slope f0 (one_ne_zero : (1:K) ≠ 0) (g:=((-1 : K))) (N:=((1 : K))) (L:=((2 : K))) (by ring) (by ring)
  have h4 : Gradient D E z t ((2 : K)) ((0 : K)) ((0 : K)) := by
    constructor <;> simp only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dw0, Ew0, Dw1, Ew1, Dw2, Ew2, Dw3, Ew3, Dw4, Ew4]
  have mt0 := h1.div h4 l0 (A:=((0 : K))) (B:=((0 : K))) (by ring) (by ring)
  have r0 := chart.response mt0 hval0 (g:=((4 : K))) (N:=((0 : K))) (L:=((1 : K))) (by ring) (by ring)
  have wgt0 := r0.clear (g:=((1 : K))) (M:=((1 : K))) (R:=((0 : K))) (by ring) (by ring)
  have t0 := times wgt0 Ew0
  have h5 : Gradient D E z t (t) ((0 : K)) ((1 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dw0, Ew0, Dw1, Ew1, Dw2, Ew2, Dw3, Ew3, Dw4, Ew4] <;> ring
  have f1 := h5.div h1 nz0 (A:=((0 : K))) (B:=((1 : K))) (by ring) (by ring)
  obtain ⟨l1,hval1⟩ := chart.slope f1 (one_ne_zero : (1:K) ≠ 0) (g:=((-1 : K))) (N:=((1 : K))) (L:=((2 : K))) (by ring) (by ring)
  have mt1 := h1.div h4 l1 (A:=((0 : K))) (B:=((0 : K))) (by ring) (by ring)
  have r1 := chart.response mt1 hval1 (g:=((4 : K))) (N:=((0 : K))) (L:=((1 : K))) (by ring) (by ring)
  have wgt1 := r1.clear (g:=((1 : K))) (M:=((1 : K))) (R:=((0 : K))) (by ring) (by ring)
  have t1 := times wgt1 Ew1
  have h6 : Gradient D E z t (z * z) ((2 : K) * z) ((0 : K)) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dw0, Ew0, Dw1, Ew1, Dw2, Ew2, Dw3, Ew3, Dw4, Ew4] <;> ring
  have f2 := h6.div h1 nz0 (A:=((2 : K) * z)) (B:=((0 : K))) (by ring) (by ring)
  obtain ⟨l2,hval2⟩ := chart.slope f2 (one_ne_zero : (1:K) ≠ 0) (g:=((-2 : K))) (N:=(z)) (L:=((1 : K))) (by ring) (by ring)
  have mt2 := h3.div h1 l2 (A:=((1 : K))) (B:=((0 : K))) (by ring) (by ring)
  have r2 := chart.response mt2 hval2 (g:=((1 : K))) (N:=((-1 : K))) (L:=((1 : K))) (by ring) (by ring)
  have wgt2 := r2.clear (g:=((1 : K))) (M:=((1 : K))) (R:=((-1 : K))) (by ring) (by ring)
  have t2 := times wgt2 Ew2
  have h7 : Gradient D E z t (z * t) (t) (z) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dw0, Ew0, Dw1, Ew1, Dw2, Ew2, Dw3, Ew3, Dw4, Ew4] <;> ring
  have f3 := h7.div h1 nz0 (A:=(t)) (B:=(z)) (by ring) (by ring)
  obtain ⟨l3,hval3⟩ := chart.slope f3 (one_ne_zero : (1:K) ≠ 0) (g:=((-1 : K))) (N:=(z + t)) (L:=((2 : K))) (by ring) (by ring)
  have mt3 := h0.div h4 l3 (A:=((2 : K))) (B:=((2 : K))) (by ring) (by ring)
  have r3 := chart.response mt3 hval3 (g:=((4 : K))) (N:=((0 : K))) (L:=((1 : K))) (by ring) (by ring)
  have wgt3 := r3.clear (g:=((1 : K))) (M:=((1 : K))) (R:=((0 : K))) (by ring) (by ring)
  have t3 := times wgt3 Ew3
  have h8 : Gradient D E z t (t * t) ((0 : K)) ((2 : K) * t) := by
    constructor <;> apply sub_eq_zero.mp <;>
      simp (config := {failIfUnchanged := false}) only [dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dw0, Ew0, Dw1, Ew1, Dw2, Ew2, Dw3, Ew3, Dw4, Ew4] <;> ring
  have f4 := h8.div h1 nz0 (A:=((0 : K))) (B:=((2 : K) * t)) (by ring) (by ring)
  obtain ⟨l4,hval4⟩ := chart.slope f4 (one_ne_zero : (1:K) ≠ 0) (g:=((-2 : K))) (N:=(t)) (L:=((1 : K))) (by ring) (by ring)
  have mt4 := h5.div h1 l4 (A:=((0 : K))) (B:=((1 : K))) (by ring) (by ring)
  have r4 := chart.response mt4 hval4 (g:=((1 : K))) (N:=((1 : K))) (L:=((1 : K))) (by ring) (by ring)
  have wgt4 := r4.clear (g:=((1 : K))) (M:=((1 : K))) (R:=((1 : K))) (by ring) (by ring)
  have t4 := times wgt4 Ew4
  have m1 := plus t0 t1 rfl
  have m2 := plus m1 t2 rfl
  have m3 := plus m2 t3 rfl
  have m4 := plus m3 t4 rfl
  have bot : ((1 : K)) ≠ 0 := by
    have s := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero r0.nz r1.nz) r2.nz) r3.nz) r4.nz)
    rw [show ((1 : K)) * ((1 : K)) * ((1 : K)) * ((1 : K)) * ((1 : K))=((1 : K))*((1 : K)) by ring] at s
    exact (mul_ne_zero_iff.mp s).1
  let tab : List (List K) := [[(w0 * ((0 : K)) + w1 * ((0 : K)) + w2 * ((-1 : K)) + w3 * ((0 : K)) + w4 * ((1 : K)))]]
  have flat : still D E tab := by
    simp [tab, still, frozen, dprod, map_add, map_sub, map_neg, dn, map_zero, Derivation.map_one_eq_zero, Derivation.leibniz_div, smul_eq_mul, zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero, Dw0, Ew0, Dw1, Ew1, Dw2, Ew2, Dw3, Ew3, Dw4, Ew4]
  have answer := chart.check bot m4 tab (by simp only [tab,grid,List.map_cons,List.map_nil,val]; ring) flat
  simpa [tab, and_assoc] using answer

end Generated

#print axioms Generated.constraints
#print axioms Cross.Separate.criterion
