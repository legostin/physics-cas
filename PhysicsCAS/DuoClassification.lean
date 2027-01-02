module

public import PhysicsCAS.DuoFit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace Cross.Duo

variable {K : Type*} [Field K] [CharZero K]

/-! Requiring one scalar to be a free wave and requiring both
scalars to be free waves give different classes, with no root assumptions. -/

def Allowed (F : Frame K) (Q : Sky K) (u v : K → Prop) :=
  ∃ A B S T, Plane F A ∧ Plane F B ∧ S≠0 ∧ T≠0 ∧
    u S ∧ v T ∧ Blend Q A B S⁻¹ T⁻¹

def AnyScalar (_ : K) : Prop := True

def Even (Q : Sky K) := Q.k=0 ∧ Q.n=0

variable {F : Frame K} {A B : Ray K} {Q : Sky K} {x y S T : K}

theorem allowed_odd (h : Travel F Q) {u v : K → Prop}
    (w : Allowed F Q u v) : Even Q := by
  obtain ⟨A,B,S,T,a,b,l,r,_,_,g⟩ := w
  exact g.odd h a b l r

theorem both_waves (h : Travel F Q) :
    Allowed F Q (Wave F) (Wave F) ↔ Pure Q := by
  constructor
  · rintro ⟨A,B,S,T,a,b,l,r,i,j,g⟩
    exact (g.transverse h a b l r i j).1
  rintro ⟨i,m,j⟩
  exact ⟨_,_,_,_,beam_plane h,both_plane F,first_ne h,second_ne h,
    first_wave h,second_wave h m,fit h i j⟩

theorem forcing (h : Travel F Q) (e : Even Q) :
    Wave F (second Q) ↔ Q.m=0 := by
  constructor
  · intro w
    exact ((both_waves h).mp
      ⟨_,_,_,_,beam_plane h,both_plane F,first_ne h,second_ne h,
        first_wave h,w,fit h e.1 e.2⟩).2.1
  exact second_wave h

theorem classification (F : Frame K) (Q : Sky K) (h : Travel F Q) :
    (Allowed F Q (Wave F) (Wave F) ↔ Pure Q) ∧
    (Allowed F Q (Wave F) AnyScalar ↔ Even Q) ∧
    (Allowed F Q AnyScalar AnyScalar ↔ Even Q) ∧
    (Even Q → Blend Q (beam Q) (both K) (first Q)⁻¹ (second Q)⁻¹ ∧
      first Q≠0 ∧ second Q≠0 ∧ Wave F (first Q) ∧ (Wave F (second Q) ↔ Q.m=0)) ∧
    (∀ A B S T, Plane F A → Plane F B → S≠0 → T≠0 → Wave F S → Wave F T →
      Blend Q A B S⁻¹ T⁻¹ →
      Maxwell F A ∧ Maxwell F B ∧ Pure Q ∧ A.b=0 ∧ B.b=0 ∧
        (F.l S=0 ∧ F.r S=0) ∧ (F.l T=0 ∧ F.r T=0)) := by
  refine ⟨both_waves h,⟨allowed_odd h,?_⟩,⟨allowed_odd h,?_⟩,?_,?_⟩
  · rintro ⟨i,j⟩
    exact ⟨_,_,_,_,beam_plane h,both_plane F,first_ne h,second_ne h,
      first_wave h,trivial,fit h i j⟩
  · rintro ⟨i,j⟩
    exact ⟨_,_,_,_,beam_plane h,both_plane F,first_ne h,second_ne h,
      trivial,trivial,fit h i j⟩
  · exact fun e => ⟨fit h e.1 e.2,first_ne h,second_ne h,first_wave h,forcing h e⟩
  exact fun _ _ _ _ a b l r i j g =>
    ⟨a.maxwell,b.maxwell,g.transverse h a b l r i j⟩

end Cross.Duo
