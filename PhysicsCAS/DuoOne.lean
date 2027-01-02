module

public import PhysicsCAS.DuoReduction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace Cross.Duo

variable {K : Type*} [Field K] [CharZero K]

/-! It suffices that just one Maxwell field have no longitudinal
component. Both fields may depend on all four coordinates. -/

variable {F : Frame K} {A B : Ray K} {Q : Sky K} {x y S T : K}

variable {a c d e f : K}

theorem fixed_mult {D : Op K} {x t : K} (q : x*a^2=t)
    (n : t≠0) (i : D t=0) (j : D a=0) : D x=0 := by
  have s := congrArg D q
  rw [dprod,dsq,i,j,mul_zero,mul_zero,add_zero] at s
  exact (mul_eq_zero.mp s).resolve_right (mul_ne_zero_iff.mp (q.symm ▸ n : x*a^2≠0)).2

theorem one_long (h : Travel F Q) (i : Maxwell F ⟨a,0,c⟩) (j : Maxwell F ⟨0,e,0⟩)
    (g : Blend Q ⟨a,0,c⟩ ⟨0,e,0⟩ x y) :
    Plane F ⟨a,0,c⟩ ∧ Plane F ⟨0,e,0⟩ := by
  obtain ⟨p,_,_,_,q⟩ := g.coefficients
  simp only [mv,zero_pow (by decide : 2≠0),mul_zero,add_zero] at p q
  obtain ⟨u,v,w,z⟩ := i
  obtain ⟨r,s,t,k⟩ := j
  simp only [map_zero] at u v w z r s t k
  have l := fixed_mult p h.p h.lp u
  have b := fixed_mult q h.q h.rq w
  have m : Fixed F e := ⟨r.symm,t.symm,s,k⟩
  refine ⟨⟨⟨z.symm,u,?_⟩,Fixed.zero F,v.symm,?_,w⟩,?_⟩
  · exact square_silent p.symm h.p h.rp b
  · exact square_silent q.symm h.q h.lq l
  exact ⟨by simp [RightMoving],m,by simp [LeftMoving]⟩

theorem half_plane (h : Travel F Q) (u : Blend Q ⟨a,0,c⟩ ⟨d,e,f⟩ S⁻¹ T⁻¹)
    (i : Maxwell F ⟨a,0,c⟩) (j : Maxwell F ⟨d,e,f⟩)
    (l : S≠0) (r : T≠0) (w : Wave F S) (z : Wave F T) : Pure Q ∧ e=0 := by
  by_cases n : e=0
  · subst e
    exact ⟨transverse_case h u i j l r w z,rfl⟩
  obtain ⟨v,k⟩ := Ratio.one_cross h i n (inv_ne_zero r) u
  subst d f
  obtain ⟨m,g⟩ := one_long h i j u
  obtain ⟨q,_,y,_⟩ := u.transverse h m g l r w z
  exact ⟨q,y⟩

def OneTransverse (F : Frame K) (Q : Sky K) :=
  ∃ A B S T, Maxwell F A ∧ Maxwell F B ∧ S≠0 ∧ T≠0 ∧ Wave F S ∧ Wave F T ∧
    Blend Q A B S⁻¹ T⁻¹ ∧ (A.b=0 ∨ B.b=0)

theorem one (h : Travel F Q) (u : Blend Q A B S⁻¹ T⁻¹)
    (i : Maxwell F A) (j : Maxwell F B) (l : S≠0) (r : T≠0)
    (w : Wave F S) (z : Wave F T) (v : A.b=0) : Pure Q ∧ B.b=0 := by
  obtain ⟨a,b,c⟩ := A
  obtain ⟨d,e,f⟩ := B
  change b=0 at v
  subst b
  exact half_plane h u i j l r w z

theorem partial_classification (F : Frame K) (Q : Sky K) (h : Travel F Q) :
    (OneTransverse F Q ↔ Pure Q) ∧
    (∀ A B S T, Maxwell F A → Maxwell F B → S≠0 → T≠0 → Wave F S → Wave F T →
      Blend Q A B S⁻¹ T⁻¹ → (A.b=0 ∨ B.b=0) → Pure Q ∧ A.b=0 ∧ B.b=0) := by
  have n (A B : Ray K) (S T : K) (i : Maxwell F A) (j : Maxwell F B)
      (l : S≠0) (r : T≠0) (w : Wave F S) (z : Wave F T)
      (u : Blend Q A B S⁻¹ T⁻¹) (v : A.b=0 ∨ B.b=0) :
      Pure Q ∧ A.b=0 ∧ B.b=0 := by
    rcases v with t|t
    · have k := one h u i j l r w z t
      exact ⟨k.1,t,k.2⟩
    have k := one h u.swap j i r l z w t
    exact ⟨k.1,k.2,t⟩
  refine ⟨⟨?_,?_⟩,n⟩
  · rintro ⟨A,B,S,T,i,j,l,r,w,z,u,v⟩
    exact (n A B S T i j l r w z u v).1
  rintro ⟨a,b,c⟩
  exact ⟨_,_,_,_,(beam_plane h).maxwell,(both_plane F).maxwell,
    first_ne h,second_ne h,first_wave h,second_wave h b,fit h a c,.inl rfl⟩

end Cross.Duo
