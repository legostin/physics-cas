module

public import PhysicsCAS.AxialModes
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace Cross.Axial

variable {K : Type*} [Field K] [CharZero K]

/-! Change the two null derivatives to differentiate with
respect to the logarithms of the two amplitudes, formally. -/

variable {F : Frame K} {D E : Op K} {p q a b c d e f x y U V : K}

theorem rescale (h : Function.Commute D E) (i : E x=0) (j : D y=0) :
    Function.Commute (x • D) (y • E) := by
  intro t
  simp only [FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,dprod,i,j,h t]
  ring

theorem scale_one (h : Function.Commute D E) (i : E x=0) :
    Function.Commute (x • D) E := by
  simpa only [one_smul] using rescale h i D.map_one_eq_zero

def scaled (l : RightMoving F x) (r : LeftMoving F y) : Frame K :=
  ⟨x • F.u,y • F.v,F.l,F.r,rescale F.uv l.1 r.1,scale_one F.ul l.2.1,
    scale_one F.ur l.2.2,scale_one F.vl r.2.1,scale_one F.vr r.2.2,F.lr⟩

theorem apply_scale (D : Op K) (x t : K) : (x • D) t=x*D t := by simp

theorem reuse (s : RightMoving F x) (t : LeftMoving F y)
    (i : x≠0) (j : y≠0) (h : Fixed (scaled s t) p) : Fixed F p := by
  obtain ⟨a,b,c,d⟩ := h
  change (x • F.u) p=0 at a
  change (y • F.v) p=0 at b
  rw [apply_scale] at a b
  exact ⟨(mul_eq_zero.mp a).resolve_left i,(mul_eq_zero.mp b).resolve_left j,c,d⟩

structure Rays (F : Frame K) (p q : K) : Prop where
  l : RightMoving F p
  r : LeftMoving F q
  dp : F.u p≠0
  dq : F.v q≠0

theorem Rays.np (h : Rays F p q) : p≠0 := nonzero h.dp
theorem Rays.nq (h : Rays F p q) : q≠0 := nonzero h.dq

def rate (D : Op K) (p : K) := p/D p

theorem silent (i : Function.Commute D E) (u : E p=0) : E (rate D p)=0 :=
  ddiv _ u (by rw [←i,u,map_zero])

theorem Rays.left (h : Rays F p q) : RightMoving F (rate F.u p) :=
  ⟨silent F.uv h.l.1,silent F.ul h.l.2.1,silent F.ur h.l.2.2⟩

theorem Rays.right (h : Rays F p q) : LeftMoving F (rate F.v q) :=
  ⟨silent F.uv.symm h.r.1,silent F.vl h.r.2.1,silent F.vr h.r.2.2⟩

def Rays.frame (h : Rays F p q) := scaled h.left h.right

theorem Rays.mode (h : Rays F p q) (i : Maxwell F ⟨p*U,b,q*U⟩) :
    Mode h.frame (p*q) (rate F.u p*p) (rate F.v q*q) U b := by
  obtain ⟨l,r,m,n⟩ := i
  simp only [dprod,h.l.1,h.l.2.1,h.r.1,h.r.2.2,zero_mul,zero_add] at l r m n
  constructor <;> simp only [frame,scaled,apply_scale,←l,←m,r,n] <;> ring

theorem Rays.phases (h : Rays F p q) :
    ∃ r s, Phases h.frame (p*q) (rate F.u p*p) (rate F.v q*q) r s := by
  let A := rate F.u p*p
  let C := rate F.v q*q
  have i : A≠0 := mul_ne_zero (div_ne_zero h.np h.dp) h.np
  have j : C≠0 := mul_ne_zero (div_ne_zero h.nq h.dq) h.nq
  refine ⟨h.frame.u A/A,h.frame.v C/C,mul_ne_zero h.np h.nq,i,j,?_,?_,?_,?_,?_,?_,
    (div_mul_cancel₀ _ i).symm,(div_mul_cancel₀ _ j).symm⟩
  · simp only [RightMoving,frame,scaled,apply_scale,dprod,h.left.1,h.left.2.1,h.left.2.2,
      h.l.1,h.l.2.1,h.l.2.2,zero_mul,mul_zero,zero_add,and_self]
  · simp only [LeftMoving,frame,scaled,apply_scale,dprod,h.right.1,h.right.2.1,h.right.2.2,
      h.r.1,h.r.2.1,h.r.2.2,zero_mul,mul_zero,zero_add,and_self]
  · simp only [frame,scaled,apply_scale,dprod,rate,h.r.1]
    have z := h.dp
    field_simp
    ring
  · simp only [frame,scaled,apply_scale,dprod,rate,h.l.1]
    have z := h.dq
    field_simp
    ring
  · simp only [frame,scaled,dprod,h.l.2.1,h.r.2.1,zero_mul,mul_zero,zero_add]
  simp only [frame,scaled,dprod,h.l.2.2,h.r.2.2,zero_mul,mul_zero,zero_add]

end Cross.Axial
