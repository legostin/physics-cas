module

public import PhysicsCAS.DuoBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace Cross.Axial

variable {K : Type*} [Field K] [CharZero K]

/-! Normalized logarithmic null derivatives along a product of
two waves. Z differentiates at fixed product. -/

def Z (F : Frame K) : Op K := F.u-F.v

theorem step (F : Frame K) (x : K) : Z F x=F.u x-F.v x := rfl

theorem zcomm {D : Op K} {F : Frame K} (u : Function.Commute F.u D)
    (v : Function.Commute F.v D) : Function.Commute (Z F) D :=
  fun x => by rw [step,step,map_sub,u x,v x]

theorem zu (F : Frame K) : Function.Commute (Z F) F.u :=
  zcomm (fun _ => rfl) F.uv.symm

theorem zv (F : Frame K) : Function.Commute (Z F) F.v :=
  zcomm F.uv (fun _ => rfl)

theorem zl (F : Frame K) : Function.Commute (Z F) F.l :=
  zcomm F.ul F.vl

theorem zr (F : Frame K) : Function.Commute (Z F) F.r :=
  zcomm F.ur F.vr

structure Phases (F : Frame K) (w a c r s : K) : Prop where
  nw : w≠0
  na : a≠0
  nc : c≠0
  wa : RightMoving F a
  wc : LeftMoving F c
  uw : F.u w=w
  vw : F.v w=w
  lw : F.l w=0
  rw : F.r w=0
  ua : F.u a=r*a
  vc : F.v c=s*c

structure Mode (F : Frame K) (w a c U b : K) : Prop where
  ub : F.u b=a*F.l U
  vb : F.v b=c*F.r U
  lb : a*F.l b=w*F.u U
  rb : c*F.r b=w*F.v U

variable {F : Frame K} {w a c r s U b V e : K}

theorem Phases.zw (g : Phases F w a c r s) : Z F w=0 := by rw [step,g.uw,g.vw,sub_self]

theorem Phases.za (g : Phases F w a c r s) : Z F a=r*a := by rw [step,g.ua,g.wa.1,sub_zero]

theorem Phases.zc (g : Phases F w a c r s) : Z F c= -(s*c) := by
  rw [step,g.vc,g.wc.1,zero_sub]

theorem Phases.vr (g : Phases F w a c r s) : F.v r=0 := by
  have e := congrArg F.v g.ua
  rw [←F.uv,g.wa.1,map_zero,dprod,g.wa.1,mul_zero,add_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_right g.na

theorem Phases.us (g : Phases F w a c r s) : F.u s=0 := by
  have e := congrArg F.u g.vc
  rw [F.uv,g.wc.1,map_zero,dprod,g.wc.1,mul_zero,add_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_right g.nc

theorem Mode.mixed (m : Mode F w a c U b) (g : Phases F w a c r s) :
    a*c*F.l (F.r U) = w*(F.u U + F.v (F.u U)) := by
  have e := congrArg F.v m.lb
  rw [dprod,dprod,g.wa.1,F.vl,m.vb,dprod,g.wc.2.1,g.vw] at e
  linear_combination e

theorem Mode.stationary (m : Mode F w a c U b) (g : Phases F w a c r s) :
    Z F U=0 := by
  have e := congrArg F.u m.rb
  rw [dprod,dprod,g.wc.1,F.ur,m.ub,dprod,g.wa.2.2,g.uw,F.uv,←F.lr] at e
  rw [step]
  apply mul_left_cancel₀ g.nw
  rw [mul_zero]
  linear_combination e-m.mixed g

theorem Mode.left (m : Mode F w a c U b) (g : Phases F w a c r s) :
    Z F (F.l b)= -r*F.l b := by
  have e := congrArg (Z F) m.lb
  rw [dprod,dprod,g.za,g.zw,zu,m.stationary g,map_zero] at e
  apply mul_left_cancel₀ g.na
  linear_combination e

theorem Mode.right (m : Mode F w a c U b) (g : Phases F w a c r s) :
    Z F (F.r b)=s*F.r b := by
  have e := congrArg (Z F) m.rb
  rw [dprod,dprod,g.zc,g.zw,zv,m.stationary g,map_zero] at e
  apply mul_left_cancel₀ g.nc
  linear_combination e

end Cross.Axial
