module

public import PhysicsCAS.CrossTriple
public import PhysicsCAS.CrossFree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! Classification for two oppositely travelling, varying profiles.
The lower bounds allow a completely unrestricted nonzero denominator.
All upper bounds below use denominator one. -/

variable {F : Frame K} {Q : Sky K}

theorem after_roots (h : Travel F Q) (r : HasRoots K) :
    (Pair F Q ↔ Pure Q) ∧ (UnitPair F Q ↔ Pure Q) ∧ Triple F Q := by
  obtain ⟨i,g,e⟩ := Fixed.imaginary F r
  obtain ⟨a,p⟩ := r Q.p
  obtain ⟨c,q⟩ := r (-Q.q)
  have j : Roots F Q := ⟨1,a,c,Fixed.one F,one_ne_zero,by rw [p,one_mul],by rw [q]; ring⟩
  have v := pair_iff h g e
  exact ⟨⟨fun u => (v.mp u).1,fun t => v.mpr ⟨t,j⟩⟩,
    ⟨fun u => (v.mp u.pair).1,fun t => (j.realize h t).pair g e⟩,three h r⟩

theorem classification (F : Frame K) (Q : Sky K)
    (p : Planar F Q) (f : Free F Q) (u : F.u Q.p ≠ 0) (v : F.v Q.q ≠ 0) :
    (∀ A B s, Maxwell F A → Maxwell F B → Match Q A B s → Result F Q A B s) ∧
    (∀ A s, Maxwell F A → ¬Match Q A A s) ∧
    (Mixed F Q ↔ Pure Q ∧ Roots F Q) ∧
    (UnitMixed F Q ↔ Pure Q ∧ Roots F Q) ∧
    TwoProducts F Q ∧
    (∀ i : K, Fixed F i → i^2= -1 → (Pair F Q ↔ Pure Q ∧ Roots F Q)) ∧
    (HasRoots K → (Pair F Q ↔ Pure Q) ∧ (UnitPair F Q ↔ Pure Q) ∧ Triple F Q) := by
  have h := (travel_iff F Q).mpr ⟨p,f,u,v⟩
  refine ⟨fun _ _ _ => rigid h,fun _ _ => no_single h,recognize h,?_,
    two_products h,fun _ => pair_iff h,after_roots h⟩
  constructor
  · rintro ⟨A,B,a,b,j⟩
    exact (recognize h).mp ⟨A,B,1,a,b,j⟩
  rintro ⟨t,r⟩
  exact r.realize h t

end Cross
