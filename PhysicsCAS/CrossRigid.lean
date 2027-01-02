module

public import PhysicsCAS.CrossTilt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! Full inheritance, constant scalar and cancellation of the remaining
background. No scalar field equation is assumed. -/

variable {F : Frame K} {Q : Sky K} {A B : Ray K} {s : K}

theorem Maxwell.inherit (f : Maxwell F A) (az : A.a≠0) (cz : A.c≠0)
    (i : A.b/A.a=0) (l : F.l (A.c/A.a)=0) (r : F.r (A.c/A.a)=0) :
    A.b=0 ∧ RightMoving F A.a ∧ LeftMoving F A.c := by
  have z := (div_eq_zero_iff.mp i).resolve_right az
  have p := f.first
  have q := f.second
  have a := f.third
  have b := f.fourth
  rw [z,map_zero] at p q a b
  have e : A.c=(A.c/A.a)*A.a := (div_mul_cancel₀ _ az).symm
  have j := congrArg F.l e
  have k := congrArg F.r e
  rw [dprod,l,p] at j
  rw [a,dprod,r] at k
  exact ⟨z,⟨b.symm,p,(mul_eq_zero.mp (show (A.c/A.a)*F.r A.a=0 by
    linear_combination -k)).resolve_left (div_ne_zero cz az)⟩,q.symm,by simpa using j,a⟩

theorem Match.inherit (h : Travel F Q) (r : Maxwell F A) (t : Maxwell F B)
    (g : Match Q A B s) :
    Q.k=0 ∧ Q.n=0 ∧ (A.b=0 ∧ RightMoving F A.a ∧ LeftMoving F A.c) ∧
    (B.b=0 ∧ RightMoving F B.a ∧ LeftMoving F B.c) := by
  obtain ⟨p,q,v,w⟩ := g.ray h
  have f := g.monic h
  obtain ⟨k,n,x,z⟩ := f.transverse h
    (f.lock h (by rw [Ray.normalize A p]; exact r) p)
    (f.swap.lock h (by rw [Ray.normalize B q]; exact t) q)
  exact ⟨k,n,r.inherit p v x (f.left h).2 (f.right h).2,
    t.inherit q w z (f.swap.left h).2 (f.swap.right h).2⟩

theorem still_scale {D : Op K} {a b p : K} (f : a*b=s*p) (n : p≠0)
    (u : D a=0) (v : D b=0) (z : D p=0) : D s=0 := by
  have h := congrArg D f
  rw [dprod,dprod,u,v,z] at h
  apply mul_right_cancel₀ n
  linear_combination -h

theorem Match.constant (h : Travel F Q) (g : Match Q A B s)
    (a : RightMoving F A.a) (b : RightMoving F B.a)
    (c : LeftMoving F A.c) (d : LeftMoving F B.c) : Fixed F s :=
  ⟨still_scale g.q h.q c.1 d.1 h.uq,
   still_scale g.p h.p a.1 b.1 h.vp,
   still_scale g.p h.p a.2.1 b.2.1 h.lp,
   still_scale g.p h.p a.2.2 b.2.2 h.rp⟩

theorem cancellation {a c d f : K} (h : Travel F Q)
    (i : a≠0) (n : s≠0) (j : Fixed F s)
    (pa : a*d=s*Q.p) (pb : c*f=s*Q.q) (m : a*f+c*d=s*Q.m)
    (r : F.v a=0) (t : F.v d=0) (u : F.u c=0) (v : F.u f=0) :
    Q.m=0 ∧ F.u a*d=a*F.u d := by
  have dp := congrArg F.u pa
  have dq := congrArg F.v pb
  have mu := congrArg F.u m
  have mv := congrArg F.v m
  simp only [dprod,map_add,u,v,r,t,j.u,j.v,h.m.u,h.m.v,
    zero_mul,mul_zero,add_zero,zero_add] at dp dq mu mv
  have mx := congrArg F.u mv
  simp only [dprod,map_add,F.uv c,F.uv f,u,v,map_zero,mul_zero,add_zero] at mx
  have nc : F.v c ≠ 0 := by
    intro z
    have e : F.v f=0 := (mul_eq_zero.mp (show a*F.v f=0 by
      rw [z,zero_mul,add_zero] at mv; exact mv)).resolve_left i
    exact mul_ne_zero n h.other (by rw [←dq,z,e]; ring)
  have l : F.u a*d = a*F.u d := by
    apply mul_left_cancel₀ nc
    linear_combination F.u a*mv - a*mx
  have b : F.u a ≠ 0 := by
    intro z
    have e : F.u d=0 := (mul_eq_zero.mp (show a*F.u d=0 by
      rw [←l,z,zero_mul])).resolve_left i
    exact mul_ne_zero n h.moves (by rw [←dp,z,e]; ring)
  refine ⟨?_,l⟩
  apply mul_left_cancel₀ (mul_ne_zero b n)
  rw [mul_zero]
  linear_combination a*mu+c*l-F.u a*m

structure Result (F : Frame K) (Q : Sky K) (A B : Ray K) (s : K) : Prop where
  pure : Pure Q
  scalar : Fixed F s
  wave : Wave F s
  first : A.b=0 ∧ RightMoving F A.a ∧ LeftMoving F A.c
  second : B.b=0 ∧ RightMoving F B.a ∧ LeftMoving F B.c

theorem rigid (h : Travel F Q) (r : Maxwell F A) (t : Maxwell F B)
    (g : Match Q A B s) : Result F Q A B s := by
  obtain ⟨k,n,a,b⟩ := g.inherit h r t
  have i := g.constant h a.2.1 b.2.1 a.2.2 b.2.2
  have m := g.m
  rw [a.1,mul_zero,zero_mul,add_zero] at m
  have v := cancellation h (g.ray h).1 g.nz i g.p g.q m
    a.2.1.1 b.2.1.1 a.2.2.1 b.2.2.1
  exact ⟨⟨k,v.1,n⟩,i,i.wave,a,b⟩

end Cross
