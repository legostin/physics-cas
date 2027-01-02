module

public import PhysicsCAS.AxialBase
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace Cross.Axial

variable {K : Type*} [Field K] [CharZero K]

/-! Rigidity once one of the normalized amplitudes changes
with the product. The transverse derivatives may still be nonzero. -/

variable {F : Frame K} {w a c r s U b V e : K}

theorem Mode.diagonal (m : Mode F w a c U b) (g : Phases F w a c r s) :
    a^2*F.l (F.l U) = w*((1-r)*F.u U + F.u (F.u U)) := by
  have e := congrArg F.u m.lb
  rw [dprod,dprod,g.ua,F.ul,m.ub,dprod,g.wa.2.1,g.uw] at e
  linear_combination e-r*m.lb

theorem Mode.equal (m : Mode F w a c U b) (g : Phases F w a c r s) :
    F.u U=F.v U := sub_eq_zero.mp (m.stationary g)

theorem Mode.rigid (m : Mode F w a c U b) (g : Phases F w a c r s)
    (u : F.u U≠0) (q : r+s=0) : r=0 ∧ s=0 := by
  suffices i : r=0 from ⟨i,by rwa [i,zero_add] at q⟩
  by_contra k
  have e := congrArg F.u q
  rw [map_add,g.us,add_zero,map_zero] at e
  have z : Z F r=0 := by rw [step,e,g.vr,sub_zero]
  have x := m.mixed g
  have t := congrArg (Z F) x
  simp only [dprod,map_add,zl F (F.r U),zr F U,zv F (F.u U),zu F U,m.stationary g,map_zero,g.za,g.zc,g.zw] at t
  have l : F.l (F.r U)=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero k g.na) g.nc)
    rw [mul_zero]
    linear_combination t/2 + a*c*F.l (F.r U)*q/2
  rw [l,mul_zero,F.uv.symm U,←m.equal g] at x
  have y := m.diagonal g
  have d : a^2*F.l (F.l U)= -w*r*F.u U := by linear_combination y-x
  have h := congrArg (Z F) d
  simp only [dprod,dsq,map_neg,g.za,g.zw,z,zl F (F.l U),zl F U,zu F U,m.stationary g,map_zero] at h
  apply mul_ne_zero (mul_ne_zero g.nw (pow_ne_zero 2 k)) u
  linear_combination r*d-h/2

theorem Mode.sync (m : Mode F w a c U b) (n : Mode F w a c V e)
    (g : Phases F w a c r s) :
    a*F.l (b*e)=c*F.r (b*e) := by
  rw [dprod,dprod]
  have i := m.rb
  have j := n.rb
  rw [←m.equal g] at i
  rw [←n.equal g] at j
  linear_combination e*m.lb+b*n.lb-e*i-b*j

theorem Mode.active (m : Mode F w a c U b) (n : Mode F w a c V e)
    (g : Phases F w a c r s) (u : F.u U≠0) (ne : e≠0)
    (h : Z F (b*e)=0) : r=0 ∧ s=0 := by
  apply m.rigid g u
  by_contra k
  have i := m.sync n g
  have t := congrArg (Z F) i
  simp only [dprod (Z F) a,dprod (Z F) c,g.za,g.zc,zl F (b*e),zr F (b*e),h,map_zero] at t
  have l : F.l (b*e)=0 := by
    apply mul_left_cancel₀ (mul_ne_zero k g.na)
    rw [mul_zero]
    linear_combination t+s*i
  have j := congrArg (Z F) l
  rw [dprod,map_add,dprod,dprod,m.left g,n.left g,map_zero] at j
  rw [dprod] at h l
  have v : F.l b≠0 := fun x => mul_ne_zero g.nw u (by rw [←m.lb,x,mul_zero])
  have y : Z F b=0 := by
    apply mul_left_cancel₀ (mul_ne_zero ne v)
    rw [mul_zero]
    linear_combination (F.l b*h-b*j+(Z F b-r*b)*l)/2
  have d : F.r b≠0 := fun x => mul_ne_zero g.nw u (by rw [m.equal g,←m.rb,x,mul_zero])
  have f : r=0 := by
    apply mul_right_cancel₀ v
    rw [zero_mul,←neg_eq_zero,←neg_mul,←m.left g,zl,y,map_zero]
  have o : s=0 := by
    apply mul_right_cancel₀ d
    rw [zero_mul,←m.right g,zr,y,map_zero]
  exact k (by rw [f,o,zero_add])

end Cross.Axial
