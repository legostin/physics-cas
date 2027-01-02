module

public import PhysicsCAS.AxialConservation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace Cross.Axial

variable {K : Type*} [Field K] [CharZero K]

/-! Reduction from four commuting derivatives. A function
constant along Z and with equal scaled transverse derivatives
turns the original scalar wave equation into the reduced one. -/

def Parallel (F : Frame K) (a c u : K) :=
  Z F u=0 ∧ a*F.l u=c*F.r u

def Reduced (F : Frame K) (w a c u : K) :=
  w*F.u (F.v u)=a*c*F.l (F.r u)

variable {F : Frame K} {w a c r s u z v y : K}

theorem Parallel.mul (m : Parallel F a c u) (n : Parallel F a c v) :
    Parallel F a c (u*v) := by
  constructor
  · rw [dprod,m.1,n.1,zero_mul,mul_zero,zero_add]
  rw [dprod,dprod]
  linear_combination v*m.2+u*n.2

theorem Parallel.add (m : Parallel F a c u) (n : Parallel F a c v) :
    Parallel F a c (u+v) := by
  constructor
  · rw [map_add,m.1,n.1,zero_add]
  rw [map_add,map_add]
  linear_combination m.2+n.2

theorem Parallel.norm (m : Parallel F a c u) (n : Parallel F a c z) (h : Parallel F a c r) :
    Parallel F a c (inner r u z u z) :=
  (m.mul m).add (h.mul (n.mul n))

theorem Parallel.reduce (m : Parallel F a c u) (i : Fixed F a) (j : Fixed F c)
    (g : Reduced F w a c u) : Null F.u (a • F.l) w u := by
  have b := congrArg F.l m.2
  rw [dprod,dprod,i.l,j.l,zero_mul,zero_add,zero_mul,zero_add] at b
  have z : F.u u=F.v u := sub_eq_zero.mp m.1
  rw [Null,apply_scale,apply_scale,dprod,i.l,zero_mul,zero_add,b]
  rw [show F.u (F.u u)=F.u (F.v u) by rw [z]]
  unfold Reduced at g
  linear_combination g

theorem Mode.parallel (m : Mode F w a c u z) (g : Phases F w a c r s) (p : Z F z=0) :
    Parallel F a c u ∧ Parallel F a c z ∧ Signal F.u (a • F.l) w u z := by
  have v : F.u z=F.v z := sub_eq_zero.mp p
  exact ⟨⟨m.stationary g,by rw [←m.ub,←m.vb,v]⟩,⟨p,by rw [m.lb,m.rb,m.equal g]⟩,
    ⟨by rw [apply_scale,m.ub],by rw [apply_scale,m.lb]⟩⟩

theorem Rays.reduce (h : Rays F u v) (m : Wave F z) :
    Reduced h.frame (u*v) (rate F.u u*u) (rate F.v v*v) z := by
  unfold Wave at m
  have e := h.right.1
  simp only [Reduced,Rays.frame,scaled,apply_scale,dprod,e,m]
  ring

end Cross.Axial
