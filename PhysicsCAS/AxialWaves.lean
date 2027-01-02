module

public import PhysicsCAS.AxialLift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace Cross.Axial

variable {K : Type*} [Field K] [CharZero K]

/-! Sharp two-versus-three test for every axial target. No
transverse or plane restriction on the two Maxwell fields and
no restriction on either scalar beyond its wave equation. -/

open Duo

theorem free_classification (F : Frame K) (Q : Sky K) (h : Travel F Q) (z : Duo.Even Q) :
    (Fits F Q (Wave F) ↔ Q.m=0) ∧
    (∀ A B S T, Maxwell F A → Maxwell F B → S≠0 → T≠0 → Wave F S → Wave F T →
      Blend Q A B S⁻¹ T⁻¹ → Q.m=0 ∧ A.b=0 ∧ B.b=0) ∧
    (∀ A S, Maxwell F A → ¬ Match Q A A S) ∧ Three F Q ∧
    (∀ A S, Plane F A → Simple F S → Maxwell F A ∧ Wave F S) ∧
    (Allowed F Q (Wave F) AnyScalar) := by
  have v (A B : Ray K) (S T : K) (i : Maxwell F A) (j : Maxwell F B)
      (l : S≠0) (r : T≠0) (s : Wave F S) (w : Wave F T)
      (g : Blend Q A B S⁻¹ T⁻¹) : Q.m=0 ∧ A.b=0 ∧ B.b=0 := by
    have a : A.b=0 ∨ B.b=0 := by
      by_contra! b
      exact impossible h z g i j l r s w b.1 b.2
    have b := (partial_classification F Q h).2 A B S T i j l r s w g a
    exact ⟨b.1.2.1,b.2⟩
  refine ⟨⟨?_,?_⟩,v,fun _ _ i => no_single h i,upper_three h ⟨Q.m,by rw [z.1];ring⟩,
    fun _ _ i l => ⟨i.maxwell,l.good.1⟩,((counts F Q h).2.2.1).mpr z⟩
  · rintro ⟨A,B,S,T,i,j,l,r,s,w,g⟩
    exact (v A B S T i j l r s w g).1
  intro m
  exact ⟨_,_,_,_,(beam_plane h).maxwell,(both_plane F).maxwell,first_ne h,second_ne h,
    first_wave h,second_wave h m,fit h z.1 z.2⟩

end Cross.Axial
