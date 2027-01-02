module

public import PhysicsCAS.CrossAttain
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

/-! Exact index support for first jets. The mixed derivative
at the same event implies a sharper criterion. No propagation of
the point constraints to nearby events is assumed. -/

def StillPossible (K : Type*) [Field K] (r h j : ℕ) :=
  ∃ A B : Coeff K, ∃ p q v w, Point r h A B p q v w ∧
    MixedJet h p q v w ∧ conv A B j ≠ 0

variable {r h j : ℕ} {A B : Coeff K} {p q v w : K}

theorem first_order (K : Type*) [Field K] [CharZero K] (t : 0<r) :
    Survives K r h j ↔ PossibleIndex r h j := by
  constructor
  · rintro ⟨A,B,p,q,v,w,e,k⟩
    exact e.limit t k
  rintro (u|⟨g,d,l,m,b⟩)
  · rcases u with x|x|x|x
    · exact low K t (.inl x)
    · exact high K t (.inl x)
    · exact low K t (.inr x)
    exact high K t (.inr x)
  exact path_reaches K t g d l m b

omit [CharZero K] in
theorem Point.same (t : 0<r) (e : Point r h A B p q v w) (m : MixedJet h p q v w) :
    h=0 := by
  by_contra n
  rw [MixedJet,ite_eq_right n] at m
  have g : 0<h := Nat.pos_of_ne_zero n
  rcases mul_eq_zero.mp m.1 with x|x
  · have a : q≠0 := fun y => e.inc (by rw [x,y];ring)
    have b := (mul_eq_zero.mp m.2).resolve_left a
    have f := e.front r t.ne'
    rw [x,zero_mul,zero_add] at f
    exact e.dec (by rw [b,(mul_eq_zero.mp f).resolve_left a];ring)
  have b : v≠0 := fun y => e.dec (by rw [x,y];ring)
  have a := (mul_eq_zero.mp m.2).resolve_right b
  have f := e.back 0 (by omega)
  rw [x,zero_mul,add_zero] at f
  exact e.inc (by rw [a,(mul_eq_zero.mp f).resolve_left b];ring)

omit [CharZero K] in
theorem Point.middle (t : 0<r) (e : Point r 0 A B p q v w)
    (m : MixedJet 0 p q v w) : conv A B r=0 := by
  rw [MixedJet,ite_eq_left rfl] at m
  have x : p≠0 := by
    intro u
    rw [u,zero_mul,zero_add] at m
    exact e.det t (by rw [u,m];ring)
  have y : v≠0 := by
    intro u
    rw [u,mul_zero,add_zero] at m
    exact e.det t (by rw [u,m];ring)
  have b := e.back 0 (by omega)
  rw [shift,ite_eq_left (by omega),Nat.sub_zero] at b
  have a := e.front r t.ne'
  rw [center (e.aligned t).1 t]
  apply mul_left_cancel₀ (mul_ne_zero x y)
  rw [mul_zero]
  linear_combination v*A 0*a + p*A r*b - A 0*A r*m

theorem both (K : Type*) [Field K] [CharZero K] (t : 0<r) (x : j=0 ∨ j=r+r) :
    StillPossible K r 0 j := by
  let A : Coeff K := fun i => if i=0 then 1 else if i=r then 1 else 0
  let B : Coeff K := fun i => if i=0 then 1 else if i=r then -1 else 0
  have a : Ends r A := fun i l m => by simp [A,l,m]
  refine ⟨A,B,1,1,1,-1,?_,?_,?_⟩
  · constructor
    · exact fun i n => a i (by omega) (by omega)
    · intro i n
      simp [B,show i≠0 by omega,show i≠r by omega]
    · simp [A,B,one_add_one_eq_two]
    · simp [A,B,t.ne']
    · intro i n
      by_cases u : i=r
      · subst i; simp [A,B,t.ne']
      simp [A,B,n,u]
    intro i n
    simp [shift,A,B,show i≠r by omega]
    split <;> simp
  · simp [MixedJet]
  rcases x with rfl|rfl
  · simp [conv,A,B]
  rw [two_terms a t]
  simp [A,B,t.ne']

theorem second_order (K : Type*) [Field K] [CharZero K] (t : 0<r) :
    StillPossible K r h j ↔ h=0 ∧ (j=0 ∨ j=r+r) := by
  constructor
  · rintro ⟨A,B,p,q,v,w,e,m,k⟩
    obtain rfl := e.same t m
    refine ⟨rfl,?_⟩
    by_contra! l
    have n : j≠r := fun x => k (by rw [x]; exact e.middle t m)
    exact k (no_other (e.aligned t).1 (e.aligned t).2 t j l.1 l.2 n)
  rintro ⟨rfl,x⟩
  exact both K t x

theorem point_rule (K : Type*) [Field K] [CharZero K] (r h j : ℕ) (t : 0<r) :
    (Survives K r h j ↔ PossibleIndex r h j) ∧
    (StillPossible K r h j ↔ h=0 ∧ (j=0 ∨ j=r+r)) :=
  ⟨first_order K t,second_order K t⟩

end Series

end Cross
