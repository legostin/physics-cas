module

public import PhysicsCAS.SeparateHorner
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross.Trace

variable {K : Type*} [Field K] [CharZero K]

/-! An algebraic projection and a conservation-law constraint
give a necessary differential equation for a scaled observable.
A univariate obstruction handles stationary and moving phases together. -/

open Separate

variable {D E : Op K} {x f g r w t u p q b c : K} {n : ℕ}

theorem locked (k : List K) (j : K) (i : j∈k) (h : j≠0)
    (a : frozen D k) (v : val x k=0) : D x=0 := by
  by_contra d
  exact h ((val_iff d a).mp v j i)

theorem regular (k : List K) (j : K) (i : j∈k) (h : j≠0)
    (a : frozen D k) (v : val x k=p)
    (speed : D x=g) (e : r*p+b*g=c) (n : c≠0) : p≠0 := by
  intro y
  have z := locked k j i h a (v.trans y)
  rw [speed] at z
  rw [y,z,mul_zero,mul_zero,zero_add] at e
  exact n e.symm

theorem conserved (w0 : w≠0) (growth : D w=g*w) (identity : w*u=t^n)
    (balance : D t=E f) (fixed : E f=0) : D u= -g*u := by
  have d := congrArg D identity
  rw [dprod,growth,D.leibniz_pow,balance,fixed,smul_zero,smul_zero] at d
  apply mul_left_cancel₀ w0
  linear_combination d

theorem remove (D : Op K) (u : D p=q) (z : r*p+b*q=c) (n : c≠0) : p≠0 := by
  intro h
  rw [h,map_zero] at u
  rw [h,←u,mul_zero,mul_zero,zero_add] at z
  exact n z.symm

theorem criterion (D E : Op K) (w0 : w≠0) (growth : D w=g*w) (identity : w*u=t^n)
    (balance : D t=E f) (k : List K) (j : K) (i : j∈k) (h : j≠0)
    (a : frozen E k) (v : val f k=0)
    (derivative : D u= -g*u → D p=q)
    (z : r*p+b*q=c) (nz : c≠0) :
    E f=0 ∧ D u= -g*u ∧ p≠0 := by
  have y := locked k j i h a v
  have e := conserved w0 growth identity balance y
  exact ⟨y,e,remove D (derivative e) z nz⟩

end Cross.Trace
