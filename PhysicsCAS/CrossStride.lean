module

public import PhysicsCAS.CrossPoint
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

/-! When both derivatives of the shorter factor are present,
its surviving indices must step by the degree gap. -/

variable {r h j : ℕ} {A B : Coeff K} {p q v w : K}

omit [CharZero K] in
theorem Point.lattice (e : Point r h A B p q v w) (gap : 0<h)
    (x : p≠0) (y : v≠0) (k : conv A B j≠0) :
    h ∣ r ∧ h ∣ j ∧ h≤j ∧ j≤r+r := by
  have b0 : B 0=0 := by
    have a := e.back 0 (by omega)
    rw [shift,ite_eq_right (by omega),mul_zero,add_zero] at a
    exact (mul_eq_zero.mp a).resolve_left y
  have bs : B (r+h)=0 := by
    have a := e.front (r+h) (by omega)
    rw [e.left _ (by omega),mul_zero,add_zero] at a
    exact (mul_eq_zero.mp a).resolve_left x
  have qn : q≠0 := fun z => e.inc (by rw [b0,z];ring)
  have ar : A r≠0 := fun z => e.dec (by rw [bs,z];ring)
  have fromB (i : ℕ) (n : B i≠0) : A i≠0 := by
    intro z
    have u := e.front i (by rintro rfl;contradiction)
    rw [z,mul_zero,add_zero] at u
    exact mul_ne_zero x n u
  have lim (i : ℕ) (n : A i≠0) : i≤r := le_of_not_gt (fun a => n (e.left _ a))
  have fromA (i : ℕ) (n : A i≠0) : h ∣ i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases z : i=0
      · rw [z]; exact dvd_zero _
      have bi : B i≠0 := by
        intro t
        have u := e.front i z
        rw [t,mul_zero,zero_add] at u
        exact mul_ne_zero qn n u
      have u := lim i n
      have s : shift h A i≠0 := by
        intro d
        have a := e.back i (by omega)
        rw [d,mul_zero,add_zero] at a
        exact mul_ne_zero y bi a
      unfold shift at s
      split at s
      · have a := dvd_add (ih (i-h) (by omega) s) (dvd_refl h)
        rwa [Nat.sub_add_cancel (by omega)] at a
      contradiction
  obtain ⟨i,l,rfl,a,b⟩ := places k
  have t := fromB l b
  have dn := fromA l t
  have hl := Nat.le_of_dvd (show 0<l by
    by_contra! u
    rw [show l=0 by omega] at b
    contradiction) dn
  exact ⟨fromA r ar,dvd_add (fromA i a) dn,by omega, Nat.add_le_add (lim i a) (lim l t)⟩

omit [CharZero K] in
theorem Point.det (t : 0<r) (e : Point r 0 A B p q v w) : p*w-q*v≠0 := by
  have a := e.back 0 (by omega)
  rw [shift,ite_eq_left (by omega),Nat.sub_zero] at a
  intro d
  have h := e.inc
  have l : v=0 := by
    apply mul_right_cancel₀ h
    rw [zero_mul]
    linear_combination p*a - A 0*d
  have m : w=0 := by
    apply mul_right_cancel₀ h
    rw [zero_mul]
    linear_combination q*a + B 0*d
  exact e.dec (by rw [l,m];ring)

omit [CharZero K] in
theorem Point.aligned (t : 0<r) (e : Point r 0 A B p q v w) : Ends r A ∧ Ends r B := by
  have f (i : ℕ) (n : i≠0) (s : i≠r) : A i=0 ∧ B i=0 := by
    have b := e.back i s
    rw [shift,ite_eq_left (by omega),Nat.sub_zero] at b
    have a := e.front i n
    constructor
    · apply mul_left_cancel₀ (e.det t)
      rw [mul_zero]
      linear_combination p*b - v*a
    apply mul_left_cancel₀ (e.det t)
    rw [mul_zero]
    linear_combination w*a - q*b
  exact ⟨fun i n s => (f i n s).1, fun i n s => (f i n s).2⟩

omit [CharZero K] in
theorem Point.limit (t : 0<r) (e : Point r h A B p q v w) (k : conv A B j ≠ 0) :
    PossibleIndex r h j := by
  by_cases m : h=0
  · subst h
    obtain ⟨a,b⟩ := e.aligned t
    left
    by_contra! n
    exact k (no_other a b t j n.1 n.2.2.2 n.2.1)
  by_cases x : p=0
  · rcases e.when_p_zero t x k with u|u
    · exact .inl (.inl u)
    exact .inl (.inr (.inr (.inl u)))
  by_cases y : v=0
  · rcases e.when_v_zero t y k with u|u
    · exact .inl (.inr (.inl u))
    exact .inl (.inr (.inr (.inr u)))
  exact .inr ⟨by omega,e.lattice (by omega) x y k⟩

end Series

end Cross
