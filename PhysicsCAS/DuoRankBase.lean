module

public import PhysicsCAS.DuoClassification
public import PhysicsCAS.CrossPolynomial
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace Cross.Duo

variable {K : Type*} [Field K] [CharZero K]

/-! Finite derivative span in one direction, over constants for
the other. This covers finite sums of separated products and,
without needing antiderivatives in the field, all mixed-zero profiles. -/

def constants (E : Op K) : Subfield K where
  carrier := {x | E x=0}
  one_mem' := E.map_one_eq_zero
  zero_mem' := map_zero E
  add_mem' := by
    intro a b ha hb
    change E a=0 at ha
    change E b=0 at hb
    change E (a+b)=0
    rw [map_add,ha,hb,add_zero]
  mul_mem' := by
    intro a b ha hb
    change E a=0 at ha
    change E b=0 at hb
    change E (a*b)=0
    rw [dprod,ha,hb,mul_zero,zero_mul,add_zero]
  neg_mem' := by
    intro a ha
    change E a=0 at ha
    change E (-a)=0
    rw [map_neg,ha,neg_zero]
  inv_mem' := fun _ => zero_inverse E

def Bounded (D E : Op K) (x : K) :=
  ∃ V : Submodule (constants E) K, V.FG ∧ x∈V ∧ ∀ t ∈ V, D t ∈ V

open Submodule

variable {D E : Op K} {x y : K}

theorem Bounded.add (h : Bounded D E x) (g : Bounded D E y) : Bounded D E (x+y) := by
  obtain ⟨V,hv,a,u⟩ := h
  obtain ⟨W,hw,b,v⟩ := g
  refine ⟨V⊔W,hv.sup hw,mem_sup.mpr ⟨x,a,y,b,rfl⟩,?_⟩
  intro t ht
  obtain ⟨r,i,s,j,rfl⟩ := mem_sup.mp ht
  rw [map_add]
  exact mem_sup.mpr ⟨_,u _ i,_,v _ j,rfl⟩

theorem Bounded.neg (h : Bounded D E x) : Bounded D E (-x) := by
  obtain ⟨V,hv,a,u⟩ := h
  exact ⟨V,hv,V.neg_mem a,u⟩

theorem Bounded.sub (h : Bounded D E x) (g : Bounded D E y) : Bounded D E (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem Bounded.mul (h : Bounded D E x) (g : Bounded D E y) : Bounded D E (x*y) := by
  obtain ⟨V,hv,a,u⟩ := h
  obtain ⟨W,hw,b,v⟩ := g
  refine ⟨V*W,hv.mul hw,mul_mem_mul a b,?_⟩
  intro t ht
  refine Submodule.mul_induction_on (C:=fun w => D w ∈ V*W) ht ?_ ?_
  · intro m i n j
    rw [dprod]
    exact add_mem (mul_mem_mul (u _ i) j) (mul_mem_mul i (v _ j))
  intro m n i j
  rw [map_add];exact add_mem i j

theorem Bounded.sq (h : Bounded D E x) : Bounded D E (x^2) := by
  rw [_root_.sq]
  exact h.mul h

theorem Bounded.diff (h : Bounded D E x) : Bounded D E (D x) := by
  obtain ⟨V,hv,a,u⟩ := h
  exact ⟨V,hv,u _ a,u⟩

theorem scale {V : Submodule (constants E) K} (e : E x=0) (h : y∈V) : x*y∈V :=
  V.smul_mem (⟨x,e⟩ : constants E) h

theorem mixed_zero (j : Function.Commute D E) (h : E (D x)=0) : Bounded D E x := by
  classical
  let s : Finset K := {1,x}
  let V := span (constants E) (s : Set K)
  have a : (1:K)∈V := subset_span (by simp [s])
  have b : x∈V := subset_span (by simp [s])
  refine ⟨V,⟨s,rfl⟩,b,?_⟩
  intro t ht
  induction ht using Submodule.span_induction with
  | mem z hz =>
    simp only [s,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · rw [D.map_one_eq_zero];exact zero_mem _
    simpa only [mul_one] using scale h a
  | zero => rw [map_zero];exact zero_mem _
  | add a b _ _ i k => rw [map_add];exact add_mem i k
  | smul r a ha i =>
    change D ((r:K)*a) ∈ V
    have z : E (r:K)=0 := r.property
    rw [dprod]
    exact add_mem (scale (by rw [←j,z,map_zero]) ha) (scale z i)

theorem left (j : Function.Commute D E) (h : E x=0) : Bounded D E x :=
  mixed_zero j (by rw [←j,h,map_zero])

theorem right (j : Function.Commute D E) (h : D x=0) : Bounded D E x :=
  mixed_zero j (by rw [h,map_zero])

end Cross.Duo
