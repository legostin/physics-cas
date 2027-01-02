module

public import PhysicsCAS.DuoRankPlane
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace Cross.Duo

variable {K : Type*} [Field K] [CharZero K]

/-! The same sharp obstruction with no uniform rank cap.
At least one Maxwell field must have zero longitudinal component,
or both Maxwell fields may be assumed planar. The denominators may
each belong to a different finite stable space. -/

def Basic (F : Frame K) (A B : Ray K) :=
  (A.b=0 ∨ B.b=0) ∨ (Plane F A ∧ Plane F B)

def TwoBounded (F : Frame K) (Q : Sky K) :=
  ∃ A B S T, Maxwell F A ∧ Maxwell F B ∧ S≠0 ∧ T≠0 ∧
    Bounded F.u F.v S ∧ Bounded F.u F.v T ∧ Blend Q A B S⁻¹ T⁻¹ ∧ Basic F A B

variable {F : Frame K} {A B : Ray K} {Q : Sky K} {x y S T : K}

theorem finite_lower (h : Travel F Q) (u : Blend Q A B S⁻¹ T⁻¹)
    (i : Maxwell F A) (j : Maxwell F B) (l : S≠0) (r : T≠0)
    (s : Bounded F.u F.v S) (w : Bounded F.u F.v T) (e : Basic F A B) : Pure Q := by
  have z : A.b=0 ∨ B.b=0 := by
    rcases e with y|⟨a,b⟩
    · exact y
    by_contra! n
    have g := u.shape h a b l r
    exact g.up (by simp [mv,g.isolated n.1,g.exchange.isolated n.2])
  obtain ⟨a,b,c⟩ := A
  obtain ⟨d,k,f⟩ := B
  change b=0 ∨ k=0 at z
  rcases z with z|z
  · subst b
    exact finite_one h u i j l r s w
  subst k
  exact finite_one h u.swap j i r l w s

theorem finite_fit (h : Travel F Q) (p : Pure Q) :
    Bounded F.u F.v (first Q) ∧ Bounded F.u F.v (second Q) := by
  have a := left F.uv h.vp
  have b := right F.uv h.uq
  refine ⟨(a.add b).sub (left F.uv h.m.v),?_⟩
  have e : second Q=Q.p⁻¹+Q.q⁻¹ := by
    have i := h.p
    have j := h.q
    rw [second,first,det,p.2.1]
    field_simp
    ring
  rw [e]
  exact (left F.uv (zero_inverse _ h.vp)).add (right F.uv (zero_inverse _ h.uq))

/-- The explicit one-free-wave formula necessarily has an infinite
derivative span for its second denominator if the middle term survives. -/
theorem second_bound (h : Travel F Q) (e : Even Q) :
    Bounded F.u F.v (second Q) ↔ Q.m=0 := by
  constructor
  · intro w
    have s := ((left F.uv h.vp).add (right F.uv h.uq)).sub (left F.uv h.m.v)
    exact (finite_lower h (fit h e.1 e.2) (beam_plane h).maxwell (both_plane F).maxwell
      (first_ne h) (second_ne h) s w (.inl (.inl rfl))).2.1
  exact fun m => (finite_fit h ⟨e.1,m,e.2⟩).2

theorem rank_classification (F : Frame K) (Q : Sky K) (h : Travel F Q) :
    (TwoBounded F Q ↔ Pure Q) ∧
    (Allowed F Q (Bounded F.u F.v) (Bounded F.u F.v) ↔ Pure Q) ∧
    (Even Q → (Bounded F.u F.v (second Q) ↔ Q.m=0)) ∧
    (∀ S, F.u (F.v S)=0 → Bounded F.u F.v S) ∧
    (∀ (n : ℕ) (a b : Fin n → K), (∀ i, F.v (a i)=0) → (∀ i, F.u (b i)=0) →
      Bounded F.u F.v (∑ i, a i*b i)) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,second_bound h,?_,?_⟩
  · rintro ⟨A,B,S,T,i,j,l,r,s,w,u,e⟩
    exact finite_lower h u i j l r s w e
  · intro p
    obtain ⟨s,w⟩ := finite_fit h p
    exact ⟨_,_,_,_,(beam_plane h).maxwell,(both_plane F).maxwell,first_ne h,second_ne h,
      s,w,fit h p.1 p.2.2,.inl (.inl rfl)⟩
  · rintro ⟨A,B,S,T,i,j,l,r,s,w,u⟩
    exact finite_lower h u i.maxwell j.maxwell l r s w (.inr ⟨i,j⟩)
  · intro p
    obtain ⟨s,w⟩ := finite_fit h p
    exact ⟨_,_,_,_,beam_plane h,both_plane F,first_ne h,second_ne h,
      s,w,fit h p.1 p.2.2⟩
  · exact fun S z => mixed_zero F.uv (by rw [←F.uv,z])
  exact fun _ a b i j => few_products F.uv _ a b (fun k _ => i k) (fun k _ => j k)

end Cross.Duo
