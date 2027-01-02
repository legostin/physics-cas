module

public import PhysicsCAS.CrossBlind
public import PhysicsCAS.CrossSchedule
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! Exchange the two directions without assuming any privilege
for either incoming wave. -/

def Frame.flip (F : Frame K) : Frame K :=
  ⟨F.v,F.u,F.r,F.l,F.uv.symm,F.vr,F.vl,F.ur,F.ul,F.lr.symm⟩

def Sky.flip (Q : Sky K) : Sky K := ⟨Q.q,Q.n,Q.m,Q.k,Q.p⟩
def Ray.flip (A : Ray K) : Ray K := ⟨A.c,A.b,A.a⟩

variable {F : Frame K} {Q : Sky K} {s : K} {A : Ray K}

theorem Maxwell.flip (x : Maxwell F A) : Maxwell F.flip A.flip :=
  ⟨x.third,x.fourth,x.first,x.second⟩

theorem Fixed.flip (x : Fixed F s) : Fixed F.flip s := ⟨x.v,x.u,x.r,x.l⟩

theorem Pair.flip (x : Pair F Q) : Pair F.flip Q.flip := by
  obtain ⟨A,B,t,a,b,n,h⟩ := x
  refine ⟨_,_,t,a.flip,b.flip,n,?_⟩
  have y := congrArg Sky.flip h
  obtain ⟨u,v,w,r,s⟩ := (show ∀ X Y : Sky K, X=Y →
      X.p=Y.p ∧ X.k=Y.k ∧ X.m=Y.m ∧ X.n=Y.n ∧ X.q=Y.q by
      intro X Y e; rw [e]; simp) _ _ y
  apply Sky.ext <;> simp only [Sky.flip,Ray.flip,add,mul,square,product] at *
  · exact u
  · linear_combination v
  · linear_combination w
  · linear_combination r
  exact s

theorem flip_iff : Pair F.flip Q.flip ↔ Pair F Q :=
  ⟨fun h => h.flip,Pair.flip⟩

end Cross
