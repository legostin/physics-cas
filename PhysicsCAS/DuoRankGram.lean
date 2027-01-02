module

public import PhysicsCAS.DuoRankPole
public import PhysicsCAS.DuoSlopes
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace Cross.Duo

variable {K : Type*} [Field K] [CharZero K]

/-! Recover the inverse of the determinant by a linear
combination of the denominators with separated coefficients.
Only one derivative of the target relation is used. -/

variable {D E : Op K} {a c d f p q t x y : K}

omit [CharZero K] in
theorem Gram.norm (g : Gram p q t a c d f x y) (i : x≠0) :
    (t*a-p*c)^2=(p*q-t^2)*(p*x⁻¹-a^2) := by
  rw [←g.first,←g.last,←g.middle]
  field_simp
  ring

omit [CharZero K] in
theorem Gram.cross (g : Gram p q t a c d f x y) :
    (t*a-p*c)*(t*d-p*f)=-(p*q-t^2)*a*d := by
  rw [←g.first,←g.last,←g.middle]
  ring

theorem Gram.extract (g : Gram p q t a c d f x y) (i : x≠0) (j : y≠0)
    (dp : E p=0) (dt : E t=0) (da : E a=0) (dd : E d=0) :
    (E q*a*d)^2=(p*q-t^2)*
      (p*((E c)^2*y⁻¹+(E f)^2*x⁻¹)-(E c*d+E f*a)^2) := by
  have h := congrArg E g.relate
  simp only [map_add,map_sub,dprod,dp,dt,da,dd,map_zero] at h
  have e : E q*a*d=(t*d-p*f)*E c + (t*a-p*c)*E f := by linear_combination h
  rw [e]
  linear_combination (E c)^2*g.swap.norm j+(E f)^2*g.norm i+2*E c*E f*g.cross

theorem Gram.edge (g : Gram p q t 0 c d f x y) (i : x≠0)
    (n : p*q-t^2≠0) (b : p≠0) (u : E p=0) (v : D c=0)
    (swap : Function.Commute D E) (s : Bounded D E x⁻¹) : Bounded D E (p*q-t^2)⁻¹ := by
  have j : c≠0 := by
    intro h
    apply g.det n
    simp [h]
  have g' : (p*q-t^2)⁻¹=x⁻¹*p⁻¹*(c⁻¹)^2 := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero b (pow_ne_zero 2 j)) n)
    field_simp
    have z := g.norm i
    field_simp at z
    apply mul_left_cancel₀ b
    linear_combination z
  rw [g']
  exact (s.mul (left swap (zero_inverse _ u))).mul (right swap (zero_inverse _ v)).sq

theorem Gram.bound (g : Gram p q t a c d f x y)
    (i : x≠0) (j : y≠0) (n : p*q-t^2≠0)
    (dp : D p≠0) (ep : E p=0) (dq : D q=0) (eq : E q≠0) (dt : E t=0)
    (da : E a=0) (dd : E d=0) (dc : D c=0) (df : D f=0)
    (swap : Function.Commute D E) (s : Bounded D E x⁻¹) (w : Bounded D E y⁻¹) :
    Bounded D E (p*q-t^2)⁻¹ := by
  by_cases ha : a=0
  · subst a
    exact g.edge i n (nonzero dp) ep dc swap s
  by_cases hd : d=0
  · subst d
    exact g.swap.edge j n (nonzero dp) ep df swap w
  have j' : D (E q)=0 := by rw [swap,dq,map_zero]
  have c' := right swap (x:=E c) (by rw [swap,dc,map_zero])
  have f' := right swap (x:=E f) (by rw [swap,df,map_zero])
  have l := (left swap ep).mul ((c'.sq.mul w).add (f'.sq.mul s))
  have r := ((c'.mul (left swap dd)).add (f'.mul (left swap da))).sq
  have z := mul_ne_zero (mul_ne_zero eq ha) hd
  have h : (p*q-t^2)⁻¹=
      (p*((E c)^2*y⁻¹+(E f)^2*x⁻¹)-(E c*d+E f*a)^2)*(E q*a*d)⁻¹^2 := by
    rw [inv_pow,←div_eq_mul_inv,eq_div_iff (pow_ne_zero 2 z),
      g.extract i j ep dt da dd,inv_mul_cancel_left₀ n]
  rw [h,mul_inv,mul_inv]
  exact (l.sub r).mul (((right swap (zero_inverse _ j')).mul
    (left swap (zero_inverse _ da))).mul (left swap (zero_inverse _ dd))).sq

end Cross.Duo
