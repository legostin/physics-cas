module

public import PhysicsCAS.CrossDegrees
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! Interior modes cannot survive the two independent first derivatives. -/

namespace Series
open Finset

def Ends (r : ℕ) (A : Coeff K) := ∀ j, j≠0 → j≠r → A j=0

variable {F : Frame K} {r : ℕ} {A B Q : Coeff K} {s : K}

omit [CharZero K] in
theorem transverse {a b c d x y p q v w : K} (i : a ≠ 0)
    (m : p*b+q*a≠0) (n : v*d+w*c≠0)
    (h : p*y+q*x=0) (j : v*y+w*x=0) (k : v*b+w*a=0) : x=0 ∧ y=0 := by
  have l : v ≠ 0 := by
    intro z
    rw [z,zero_mul,zero_add] at k
    have e := (mul_eq_zero.mp k).resolve_right i
    exact n (by rw [z,e];ring)
  have f : y*a=x*b := by
    apply mul_left_cancel₀ l
    linear_combination a*j - x*k
  have e : x=0 := by
    apply mul_left_cancel₀ m
    linear_combination a*h - p*f
  rw [e,mul_zero,add_zero] at j
  exact ⟨e,(mul_eq_zero.mp j).resolve_left l⟩

theorem endpoints (a : Beam F r A) (b : Beam F r B)
    (m : Moving F (r+r) Q) (h : Represents Q A B s)
    (p : 0<r) : Ends r A ∧ Ends r B := by
  have i := h.flat a b m p p
  have v := h.back a b i 0
  rw [add_zero,m.last _ (by omega),mul_zero] at v
  have e := (mul_ne_zero_iff.mp
    (show A 0*B 0≠0 by rw [h.leading]; exact mul_ne_zero h.nz (nonzero m.p))).1
  have l : F.u (A 0)*B 0+F.u (B 0)*A 0≠0 := by
    rw [h.front a b i]; exact mul_ne_zero h.nz m.p
  have t : F.v (A r)*B r+F.v (B r)*A r≠0 := by
    rw [h.back a b i]; exact mul_ne_zero h.nz m.q
  have w (j : ℕ) (x : j≠0) (y : j≠r) : A j=0 ∧ B j=0 := by
    apply transverse e l t _ _ v
    · rw [h.front a b i,m.start _ x,mul_zero]
    rw [h.back a b i,m.last _ (by omega),mul_zero]
  exact ⟨fun j x y => (w j x y).1,fun j x y => (w j x y).2⟩

omit [CharZero K] in
theorem two_terms (a : Ends r A) (p : 0<r) (B : Coeff K) (j : ℕ) :
    conv A B j = A 0*B j + if r≤j then A r*B (j-r) else 0 := by
  have e := sum_congr (s₁:=range (j+1)) (s₂:=range (j+1)) rfl
    (f:=fun i => A i*B (j-i))
    (g:=fun i => (if i=0 then A 0*B j else 0)+(if i=r then A r*B (j-r) else 0))
    (by
      intro i _
      by_cases h : i=0
      · subst i
        simp [p.ne]
      by_cases k : i=r
      · subst i
        simp [p.ne']
      simp [h,k,a i h k])
  rw [conv,e,sum_add_distrib]
  simp

omit [CharZero K] in
theorem center (a : Ends r A) (p : 0<r) (B : Coeff K) :
    conv A B r=A 0*B r+A r*B 0 := by
  simp [two_terms a p]

omit [CharZero K] in
theorem no_other (a : Ends r A) (b : Ends r B) (p : 0<r)
    (j : ℕ) (n : j≠0) (q : j≠r+r) (z : j≠r) : conv A B j=0 := by
  rw [two_terms a p,b j n z,mul_zero,zero_add]
  split
  · rw [b (j-r) (by omega) (by omega),mul_zero]
  rfl

end Series

end Cross
