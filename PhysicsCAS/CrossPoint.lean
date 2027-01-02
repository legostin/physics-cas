module

public import PhysicsCAS.CrossModes
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

namespace Series
open Finset

/-! Units are fixed. At one event there is no inference from
a nonzero derivative to a nonzero value. The ordered degrees are r
and r+h. The field directions p,q act on the first entries, v,w
on the last. Shifting by h records the distinct degrees. -/

def shift (h : ℕ) (A : Coeff K) (j : ℕ) := if h≤j then A (j-h) else 0

structure Point (r h : ℕ) (A B : Coeff K) (p q v w : K) : Prop where
  left : ∀ i, r<i → A i=0
  right : ∀ i, r+h<i → B i=0
  inc : p*B 0+q*A 0 ≠ 0
  dec : v*B (r+h)+w*A r ≠ 0
  front : ∀ j, j≠0 → p*B j + q*A j=0
  back : ∀ j, j≠r+h → v*B j + w*shift h A j=0

/-- The one additional mixed derivative. Both possible powers are interior. -/
def MixedJet (h : ℕ) (p q v w : K) :=
  if h=0 then p*w+q*v=0 else p*w=0 ∧ q*v=0

def PossibleIndex (r h j : ℕ) :=
  (j=h ∨ j=r ∨ j=r+h ∨ j=r+r) ∨ (0<h ∧ h ∣ r ∧ h ∣ j ∧ h≤j ∧ j≤r+r)

variable {r h j : ℕ} {A B : Coeff K} {p q v w : K}

omit [CharZero K] in
theorem places (k : conv A B j ≠ 0) :
    ∃ i l, i+l=j ∧ A i≠0 ∧ B l≠0 := by
  by_contra! n
  apply k
  apply sum_eq_zero
  intro i e
  rw [mem_range] at e
  by_cases a : A i=0
  · rw [a,zero_mul]
  rw [n i (j-i) (by omega) a,mul_zero]

omit [CharZero K] in
theorem Point.when_p_zero (e : Point r h A B p q v w)
    (t : 0<r) (f : p=0) (k : conv A B j ≠ 0) : j=h ∨ j=r+h := by
  obtain ⟨i,l,rfl,a,b⟩ := places k
  have n : q ≠ 0 := fun z => e.inc (by rw [f,z];ring)
  have c (m : ℕ) (x : m≠0) : A m=0 := by
    have u := e.front m x
    rw [f,zero_mul,zero_add] at u
    exact (mul_eq_zero.mp u).resolve_left n
  have z : i=0 := by_contra fun x => a (c i x)
  rw [z,zero_add]
  have d : v ≠ 0 := fun x => e.dec (by rw [x,c r t.ne']; ring)
  by_cases g : l=r+h
  · exact .inr g
  left
  by_contra m
  have s : shift h A l=0 := by
    unfold shift
    split
    · exact c _ (by omega)
    rfl
  have u := e.back l g
  rw [s,mul_zero,add_zero] at u
  exact mul_ne_zero d b u

omit [CharZero K] in
theorem Point.when_v_zero (e : Point r h A B p q v w)
    (t : 0<r) (f : v=0) (k : conv A B j ≠ 0) : j=r ∨ j=r+r := by
  obtain ⟨i,l,rfl,a,b⟩ := places k
  have n : w ≠ 0 := fun z => e.dec (by rw [f,z];ring)
  have c (m : ℕ) (x : m≠r) : A m=0 := by
    have u := e.back (m+h) (by omega)
    rw [shift,ite_eq_left (by omega),Nat.add_sub_cancel,f,zero_mul,zero_add] at u
    exact (mul_eq_zero.mp u).resolve_left n
  have z : i=r := by_contra fun x => a (c i x)
  rw [z]
  have d : p ≠ 0 := fun x => e.inc (by rw [x,c 0 t.ne]; ring)
  by_cases g : l=0
  · left; omega
  right
  by_contra m
  have u := e.front l g
  rw [c l (by omega),mul_zero,add_zero] at u
  exact mul_ne_zero d b u

end Series

end Cross
