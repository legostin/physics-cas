module

public import PhysicsCAS.DuoClassification
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace Cross.Duo

variable {K : Type*} [Field K] [CharZero K]

/-! A two-by-two elimination for fields with zero longitudinal
Maxwell components. They need not inherit planar symmetry. -/

variable {D E : Op K} {a c d f p q t x y : K}

structure Gram (p q t a c d f x y : K) : Prop where
  first : x*a^2+y*d^2=p
  last : x*c^2+y*f^2=q
  middle : x*a*c+y*d*f=t

omit [CharZero K] in
theorem Gram.swap (g : Gram p q t a c d f x y) : Gram p q t d f a c y x :=
  ⟨(add_comm _ _).trans g.first,(add_comm _ _).trans g.last,(add_comm _ _).trans g.middle⟩

omit [CharZero K] in
theorem Gram.det (g : Gram p q t a c d f x y) (n : p*q-t^2≠0) : a*f-c*d≠0 := by
  intro h
  apply n
  rw [←g.first,←g.last,←g.middle]
  linear_combination x*y*(a*f-c*d)*h

omit [CharZero K] in
theorem Gram.relate (g : Gram p q t a c d f x y) :
    p*c*f+q*a*d-t*(a*f+c*d)=0 := by
  rw [←g.first,←g.last,←g.middle]
  ring

omit [CharZero K] in
theorem singular {u v w z : K} (n : x≠0 ∨ y≠0)
    (i : u*x+v*y=0) (j : w*x+z*y=0) : u*z-v*w=0 := by
  rcases n with h|h
  · apply mul_right_cancel₀ h
    rw [zero_mul]
    linear_combination z*i-v*j
  apply mul_right_cancel₀ h
  rw [zero_mul]
  linear_combination u*j-w*i

omit [CharZero K] in
theorem vanish {i j k l : K} (n : p*q-t^2≠0)
    (m : p*c*f+q*a*d-t*(a*f+c*d)=0)
    (u : i≠0 ∨ j≠0) (v : k≠0 ∨ l≠0)
    (r : (q*d-t*f)*i+(q*a-t*c)*j=0)
    (s : (p*f-t*d)*k+(p*c-t*a)*l=0)
    (z : l*i+k*j=0) : a*f+c*d=0 := by
  have f1 := singular u r z
  have f2 : (q*d-t*f)*k+(-(q*a-t*c))*l=0 := by linear_combination f1
  have f3 := singular v f2 s
  apply mul_left_cancel₀ n
  rw [mul_zero]
  linear_combination f3 + 2*t*m

theorem Gram.one_axis (g : Gram p q t a c d f x y)
    (n : p*q-t^2≠0) (m : t≠0) (b : q≠0)
    (h : Function.Commute D E)
    (dp : D p=0) (dq : D q=0) (dt : D t=0) (dc : D c=0) (df : D f=0)
    (ep : E p=0) (eq : E q=0) (et : E t=0) (ea : E a=0) (ed : E d=0) :
    (D a=0 ∧ D d=0) ∨ (E c=0 ∧ E f=0) := by
  by_contra! vars
  have u : D a≠0 ∨ D d≠0 := by by_contra! w; exact vars.1 w.1 w.2
  have v : E c≠0 ∨ E f≠0 := by by_contra! w; exact vars.2 w.1 w.2
  have L := g.relate
  have r : (q*d-t*f)*D a+(q*a-t*c)*D d=0 := by
    have i := congrArg D L
    simp only [map_add,map_sub,dprod,map_zero,dp,dq,dt,dc,df] at i
    linear_combination i
  have s : (p*f-t*d)*E c+(p*c-t*a)*E f=0 := by
    have i := congrArg E L
    simp only [map_add,map_sub,dprod,map_zero,ep,eq,et,ea,ed] at i
    linear_combination i
  have k := congrArg E r
  simp only [map_add,map_sub,dprod,map_zero,eq,ed,ea,et,←h a,←h d] at k
  have z : E f*D a+E c*D d=0 := by
    apply mul_left_cancel₀ m
    rw [mul_zero]
    linear_combination -k
  have j := vanish n L u v r s z
  have i := congrArg D j
  simp only [map_add,dprod,dc,df,map_zero] at i
  have w : f*D a+c*D d=0 := by linear_combination i
  apply g.det n
  apply mul_left_cancel₀ b
  rw [mul_zero]
  linear_combination -(singular u r w)

end Cross.Duo
