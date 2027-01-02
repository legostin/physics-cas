module

public import PhysicsCAS.AxialDescend
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace Cross.Axial

variable {K : Type*} [Field K] [CharZero K]

/-! For an axial target and any two Maxwell factors, no symmetry
assumption on the factors or on the scalars. The only profiles left
open by this obstruction are two inverse squares at once. -/

open Duo

def Fits (F : Frame K) (Q : Sky K) (W : K → Prop) :=
  ∃ A B S T, Maxwell F A ∧ Maxwell F B ∧ S≠0 ∧ T≠0 ∧ W S ∧ W T ∧ Blend Q A B S⁻¹ T⁻¹

variable {F : Frame K} {Q : Sky K} {A B : Ray K} {S T : K}

theorem reduction (h : Travel F Q) (z : Even Q) (v : ¬ Special F Q)
    (g : Blend Q A B S⁻¹ T⁻¹) (i : Maxwell F A) (j : Maxwell F B)
    (l : T≠0) : A.b=0 ∨ B.b=0 := by
  by_contra! b
  exact v (obstruction h z g i j (inv_ne_zero l) b.1 b.2)

theorem free (h : Travel F Q) (z : Even Q) (v : ¬ Special F Q) :
    Fits F Q (Wave F) ↔ Pure Q := by
  rw [←(partial_classification F Q h).1]
  constructor
  · rintro ⟨A,B,S,T,i,j,k,l,w,y,g⟩
    exact ⟨A,B,S,T,i,j,k,l,w,y,g,reduction h z v g i j l⟩
  rintro ⟨A,B,S,T,i,j,k,l,w,y,g,_⟩
  exact ⟨A,B,S,T,i,j,k,l,w,y,g⟩

theorem bounded (h : Travel F Q) (z : Even Q) (v : ¬ Special F Q) :
    Fits F Q (Bounded F.u F.v) ↔ Pure Q := by
  rw [←(rank_classification F Q h).1]
  constructor
  · rintro ⟨A,B,S,T,i,j,k,l,w,y,g⟩
    exact ⟨A,B,S,T,i,j,k,l,w,y,g,.inl (reduction h z v g i j l)⟩
  rintro ⟨A,B,S,T,i,j,k,l,w,y,g,_⟩
  exact ⟨A,B,S,T,i,j,k,l,w,y,g⟩

theorem classification (F : Frame K) (Q : Sky K) (h : Travel F Q) (z : Duo.Even Q) :
    (Special F Q ↔ InverseSquare F.u Q.p ∧ InverseSquare F.v Q.q) ∧
    (∀ A B x y, Blend Q A B x y → Maxwell F A → Maxwell F B →
      y≠0 → A.b≠0 → B.b≠0 → Special F Q) ∧
    (¬ Special F Q → (Fits F Q (Wave F) ↔ Pure Q) ∧
      (Fits F Q (Bounded F.u F.v) ↔ Pure Q) ∧
      (∀ A B S T, Maxwell F A → Maxwell F B → S≠0 → T≠0 → Wave F S → Wave F T →
        Blend Q A B S⁻¹ T⁻¹ → A.b=0 ∧ B.b=0)) ∧ Three F Q := by
  refine ⟨and_congr (inverse_square h.moves) (inverse_square h.other),
    fun _ _ _ _ g i j => obstruction h z g i j,?_,upper_three h ⟨Q.m,by rw [z.1];ring⟩⟩
  intro v
  refine ⟨free h z v,bounded h z v,?_⟩
  intro A B S T i j k l w y g
  exact ((partial_classification F Q h).2 A B S T i j k l w y g
    (reduction h z v g i j l)).2

end Cross.Axial
