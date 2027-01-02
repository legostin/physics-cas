module

public import PhysicsCAS.AxialAlign
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace Cross.Axial

variable {K : Type*} [Field K] [CharZero K]

/-! The unnormalized shape obstruction, first working where
one profile has a square root. The second root is supplied by the fit. -/

open Duo

def Euler (D : Op K) (P : K) := 2*P*D (D P)=3*(D P)^2

def Special (F : Frame K) (Q : Sky K) := Euler F.u Q.p ∧ Euler F.v Q.q

variable {F : Frame K} {D E : Op K} {p q a b c d e f x y U V : K}

variable {Q : Sky K} {A B : Ray K}

theorem speed_euler (h : D (rate D p*p)=0) (d : D p≠0) : Euler D (p^2) := by
  have i : rate D p*p*D p=p^2 := by rw [rate];field_simp
  have k := congrArg D i
  rw [dprod,h,dsq] at k
  rw [Euler,dsq,dprod,dprod,dn]
  linear_combination 4*p*D p*k-4*p*D (D p)*i

theorem root_case (h : Travel F Q) (r : Rays F p q) (u : p^2=Q.p) (v : q^2=Q.q)
    (nb : b≠0) (ne : e≠0) (m : Maxwell F ⟨p*U,b,q*U⟩) (n : Maxwell F ⟨p*V,e,q*V⟩)
    (f : b*e=((p*q-Q.m/2)/2)*(U*V)) :
    Special F Q ∧ Z r.frame U=0 ∧ Z r.frame V=0 ∧ Z r.frame b=0 ∧ Z r.frame e=0 := by
  obtain ⟨g,k,i⟩ := r.phases
  have z : Fixed r.frame (Q.m/2) := by
    have t := h.m.div (Fixed.two F)
    constructor <;> simp only [Rays.frame,scaled,apply_scale,t.u,t.v,t.l,t.r,mul_zero]
  have a : r.frame.u ((p*q-Q.m/2)/2)≠0 := by
    rw [r.frame.u.leibniz_div_const _ _ (dn _ 2),map_sub,i.uw,z.u,sub_zero,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (by norm_num)) i.nw
  have l : r.frame.l ((p*q-Q.m/2)/2)=0 :=
    ddiv _ (by rw [map_sub,i.lw,z.l,sub_zero]) (dn _ 2)
  have y : Z r.frame ((p*q-Q.m/2)/2)=0 :=
    ddiv _ (by rw [map_sub,i.zw,step,z.u,z.v,sub_zero,sub_zero]) (dn _ 2)
  obtain ⟨ra,rc,rest⟩ := modes (r.mode m) (r.mode n) i nb ne f a l y
  have take {t : K} (g : Fixed r.frame t) : Fixed F t :=
    reuse r.left r.right (div_ne_zero r.np r.dp) (div_ne_zero r.nq r.dq) g
  refine ⟨⟨?_,?_⟩,rest⟩
  · rw [←u];exact speed_euler (take ra).u r.dp
  rw [←v];exact speed_euler (take rc).v r.dq

theorem root_obstruction (h : Travel F Q) (z : Even Q)
    (g : Blend Q A B x y) (i : Maxwell F A) (j : Maxwell F B)
    (ny : y≠0) (nb : A.b≠0) (ne : B.b≠0) (u : p^2=Q.p) : Special F Q := by
  obtain ⟨a,b,c⟩ := A
  obtain ⟨d,e,f⟩ := B
  obtain ⟨q,U,V,v,ha,hc,hd,hf,s,t⟩ := align g ny ne z h.p u
  subst a c d f
  exact (root_case h (Rays.mk_of h u v) u v nb ne i j (ortho g s t)).1

end Cross.Axial
