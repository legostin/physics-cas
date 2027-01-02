module

public import PhysicsCAS.SeparateChart
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross.Separate

variable {K : Type*} [Field K] [CharZero K]

/-! Convert the first derivative, differentiate the resulting
rational expression, and clear only factors proved nonzero.
The same combination rule works for ordinary and logarithmic
derivatives. -/

structure Result (E : Op K) (J V f N L : K) : Prop where
  nz : L≠0
  rate : L*(J*E f)=V*N

variable {D E : Op K} {z t U V a b c d f r i j σ g N L J h : K}

theorem Chart.slope (p : Chart D E z t U V a b c d)
    (u : Motion D E z t f r i j) (v : σ≠0)
    (num : U*(i*d-j*c)=g*N) (den : (a*d-b*c)*r*σ=g*L) :
    L≠0 ∧ D f/σ=N/L := by
  have m := mul_ne_zero (mul_ne_zero p.jac u.nz) v
  rw [den] at m
  obtain ⟨w,x⟩ := mul_ne_zero_iff.mp m
  refine ⟨x,?_⟩
  rw [div_eq_div_iff v x]
  apply mul_left_cancel₀ w
  linear_combination D f * (-den) + (a*d-b*c)*σ*u.dp + i*σ*p.dz +
    j*σ*p.dt + σ*num

theorem Chart.response (p : Chart D E z t U V a b c d)
    (u : Motion D E z t h r i j) (v : f=h)
    (num : a*j-b*i=g*N) (den : r=g*L) :
    Result E (a*d-b*c) V f N L := by
  have n := u.nz
  rw [den] at n
  obtain ⟨w,x⟩ := mul_ne_zero_iff.mp n
  refine ⟨x,?_⟩
  rw [v]
  apply mul_left_cancel₀ w
  linear_combination -((a*d-b*c)*E h)*den + (a*d-b*c)*u.ep +
    i*p.ez + j*p.et + V*num

theorem Result.clear {M R : K} (u : Result E J V f N L)
    (den : M=L*g) (num : N*g=R) : M*(J*E f)=V*R := by
  rw [den,←num,mul_assoc V N g |>.symm,←u.rate]
  ring

theorem Result.last (u : Result E J V f N L) : L*(J*E f)=V*N := u.rate

theorem plus {M R : K} (p : L*(J*E f)=V*N) (q : L*(J*E h)=V*M)
    (r : N+M=R) : L*(J*E (f+h))=V*R := by
  rw [map_add,r.symm]
  linear_combination p+q

theorem times (p : L*(J*E f)=V*N) (q : E g=0) :
    L*(J*E (g*f))=V*(g*N) := by
  rw [dprod,q]
  linear_combination g*p

theorem Chart.check (p : Chart D E z t U V a b c d)
    (v : L≠0) (u : L*((a*d-b*c)*E f)=V*N)
    (coeff : List (List K)) (table : N=grid z t coeff) (h : still D E coeff) :
    E f=0 ↔ ∀ row ∈ coeff, ∀ s ∈ row, s=0 := by
  rw [←grid_iff p.independent coeff h,←table]
  constructor
  · intro m
    rw [m,mul_zero,mul_zero] at u
    exact (mul_eq_zero.mp u.symm).resolve_left p.v
  intro n
  rw [n,mul_zero] at u
  exact (mul_eq_zero.mp ((mul_eq_zero.mp u).resolve_left v)).resolve_left p.jac

end Cross.Separate
