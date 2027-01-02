module

public import PhysicsCAS.AxialNormalize
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace Cross.Axial

variable {K : Type*} [Field K] [CharZero K]

/-! A target with zero odd coefficients. If both longitudinal
components are nonzero, the endpoints of the two Maxwell fields
must be proportional. A common square root fixes the frame. -/

open Duo

variable {F : Frame K} {D E : Op K} {p q a b c d e f x y U V : K}

variable {Q : Sky K} {A B : Ray K}

theorem align (g : Blend Q ⟨a,b,c⟩ ⟨d,e,f⟩ x y)
    (ny : y≠0) (ne : e≠0) (m : Even Q) (h : Q.p≠0) (ip : p^2=Q.p) :
    ∃ q U V, q^2=Q.q ∧ a=p*U ∧ c=q*U ∧ d=p*V ∧ f=q*V ∧
      x*U^2+y*V^2=1 ∧ x*U*b+y*V*e=0 := by
  obtain ⟨u,k,_,l,v⟩ := g.coefficients
  simp only [mv,side,m.1,m.2] at u k l v
  have i : x*a*b+y*d*e=0 := (mul_eq_zero.mp k).resolve_left (by norm_num)
  have j : x*c*b+y*f*e=0 := (mul_eq_zero.mp l).resolve_left (by norm_num)
  have na : a≠0 := by
    intro w
    rw [w,mul_zero,zero_mul,zero_add] at i
    have z := (mul_eq_zero.mp ((mul_eq_zero.mp i).resolve_right ne)).resolve_left ny
    exact h (by rw [←u,w,z];ring)
  have np : p≠0 := fun z => h (by rw [←ip,z];ring)
  have t : a*f=c*d := by
    apply mul_left_cancel₀ (mul_ne_zero ny ne)
    linear_combination a*j-c*i
  refine ⟨c*p/a,a/p,d/p,?_,by field_simp,by field_simp,by field_simp,?_,?_,?_⟩
  · rw [←v,div_pow,mul_pow,ip,←u]
    field_simp
    linear_combination -y*(c*d+a*f)*t
  · field_simp
    linear_combination t
  · field_simp
    linear_combination u-ip
  field_simp
  linear_combination i

theorem ortho (g : Blend Q ⟨p*U,b,q*U⟩ ⟨p*V,e,q*V⟩ x y)
    (h : x*U^2+y*V^2=1) (k : x*U*b+y*V*e=0) :
    b*e=((p*q-Q.m/2)/2)*(U*V) := by
  have m := g.coefficients.2.2.1
  simp only [mid] at m
  linear_combination (b*V+e*U)*k + (p*q*U*V/2-b*e)*h - U*V*m/4

theorem Rays.mk_of (h : Travel F Q) (i : p^2=Q.p) (j : q^2=Q.q) :
    Rays F p q := by
  refine ⟨h.right (Fixed.one F) (by rw [one_mul,i]),h.left (Fixed.one F)
    (by rw [one_mul,j]),?_,?_⟩
  · intro z
    apply h.moves
    rw [←i,dsq,z,mul_zero]
  intro z
  apply h.other
  rw [←j,dsq,z,mul_zero]

end Cross.Axial
