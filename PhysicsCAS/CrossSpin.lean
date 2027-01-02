module

public import PhysicsCAS.CrossReduce
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! Exact criterion for planar products of two arbitrary positive
degrees. A positive degree is twice the helicity in this convention. -/

namespace Series
open Finset

variable {F : Frame K} {r t : ℕ} {A B Q : Coeff K} {s a b c d : K}

def pair (r : ℕ) (a c : K) : Coeff K :=
  fun j => if j=0 then a else if j=r then c else 0

def Possible (F : Frame K) (r t : ℕ) (Q : Coeff K) :=
  ∃ A B s, Beam F r A ∧ Beam F t B ∧ Represents Q A B s

omit [CharZero K] in
theorem pair_ends (r : ℕ) (a c : K) : Ends r (pair r a c) := by
  intro j i n
  simp [pair,i,n]

theorem pair_beam (p : 0<r) (x : RightMoving F a) (y : LeftMoving F c) :
    Beam F r (pair r a c) := by
  constructor
  · exact fun j e => pair_ends _ _ _ _ (by omega) e.ne'
  · intro j n
    by_cases k : j=r <;> simp [pair,n,k,y.1,p.ne']
  · intro j n
    by_cases k : j=0 <;> simp [pair,n,k,x.1]
  · intro j
    unfold pair
    split_ifs <;> simp [x.2.1,y.2.1]
  intro j
  unfold pair
  split_ifs <;> simp [x.2.2,y.2.2]

omit [CharZero K] in
theorem realize (p : 0<r) (e : Ends (r+r) Q)
    (x : Q 0=a*b) (y : Q (r+r)=c*d) (z : a*d+c*b=0) :
    Represents Q (pair r a c) (pair r b d) 1 := by
  refine ⟨one_ne_zero,fun j => ?_⟩
  rw [one_mul]
  by_cases h : j=0
  · simp [h,conv,pair,x]
  by_cases k : j=r+r
  · rw [k,two_terms (pair_ends _ _ _) p,y,ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
    simp [pair,p.ne']
  rw [e j h k]
  by_cases l : j=r
  · rw [l,center (pair_ends _ _ _) p]
    simpa [pair,p.ne'] using z
  exact no_other (pair_ends _ _ _) (pair_ends _ _ _) p j h k l

theorem sufficient (p : 0<r) (m : Moving F (r+r) Q)
    (e : Ends (r+r) Q) (g : Roots F (triple r Q)) :
    ∃ A B, Beam F r A ∧ Beam F r B ∧ Represents Q A B 1 := by
  obtain ⟨t,x,y,i,_,j,k⟩ := g
  have v := compress p m
  have a := v.right i j
  have b := v.left i.neg k
  refine ⟨_,_,pair_beam p a b,pair_beam p (a:=t*x) (c:=-t*y) ?_ ?_,
    realize p e ?_ ?_ (by ring)⟩
  · simp only [RightMoving,dprod,i.v,i.l,i.r,a.1,a.2.1,a.2.2,zero_mul,mul_zero,
      add_zero,true_and]
  · simp only [LeftMoving,dprod,i.neg.u,i.neg.l,i.neg.r,b.1,b.2.1,b.2.2,zero_mul,
      mul_zero,add_zero,true_and]
  · change Q 0=t*x^2 at j
    rw [j];ring
  change Q (r+r)= -t*y^2 at k
  rw [k];ring

theorem degree_rule (F : Frame K) (r t : ℕ) (Q : Coeff K)
    (p : 0<r) (q : 0<t) (m : Moving F (r+t) Q) :
    (Possible F r t Q ↔ r=t ∧ Ends (r+t) Q ∧ Roots F (triple r Q)) ∧
    (∀ A B s, Beam F r A → Beam F t B → Represents Q A B s →
      Fixed F s ∧ Ends r A ∧ Ends t B) ∧
    (Possible F r t Q → ∃ A B, Beam F r A ∧ Beam F t B ∧ Represents Q A B 1) := by
  have n : Possible F r t Q → r=t ∧ Ends (r+t) Q ∧ Roots F (triple r Q) := by
    rintro ⟨A,B,s,a,b,h⟩
    obtain ⟨j,_,_,_,k⟩ := arbitrary p q a b m h
    exact ⟨j,k⟩
  have w : r=t ∧ Ends (r+t) Q ∧ Roots F (triple r Q) →
      ∃ A B, Beam F r A ∧ Beam F t B ∧ Represents Q A B 1 := by
    rintro ⟨rfl,e,g⟩
    exact sufficient p m e g
  refine ⟨⟨n,fun j => ?_⟩,?_,fun h => w (n h)⟩
  · obtain ⟨A,B,a,b,h⟩ := w j
    exact ⟨A,B,1,a,b,h⟩
  intro A B s a b h
  obtain ⟨_,i,j,k,_⟩ := arbitrary p q a b m h
  exact ⟨i,j,k⟩

end Series

end Cross
