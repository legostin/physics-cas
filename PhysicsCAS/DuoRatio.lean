module

public import PhysicsCAS.DuoTransverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 2000000
@[expose] public section
noncomputable section
namespace Cross.Duo

variable {K : Type*} [Field K] [CharZero K]

namespace Ratio

/-! A separability obstruction for the plane-field coefficients.
z is the ratio a/c of a transverse Maxwell field, t the contribution
of the second longitudinal mode. p and q are the two moving profiles. -/

def offset (k l m t : K) := -m*t+k*l+2*t^2
def left (k l z t : K) := -k^2+(k*l-2*t^2)*z
def right (k l z t : K) := -l^2*z+k*l-2*t^2
def jac (k l z t : K) := (k-l*z)^2+4*t^2*z

structure Data (D E : Op K) (p q k l m z t : K) : Prop where
  dp : D p ≠ 0
  eq : E q ≠ 0
  ep : E p=0
  dq : D q=0
  dk : D k=0
  dl : D l=0
  dm : D m=0
  ek : E k=0
  el : E l=0
  em : E m=0
  nz : z≠0
  nt : t≠0
  first : p*t=k^2-z*offset k l m t
  last : q*z*t=l^2*z-offset k l m t
  independent : E (D p)=0
  separate : E (D z/z)=0

variable {D E : Op K} {p q k l m z t a c : K}

omit [CharZero K] in
theorem jac_sum (k l z t : K) : left k l z t + z*right k l z t= -jac k l z t := by
  unfold left right jac
  ring

theorem rates (D : Op K) (u : D k=0) (v : D l=0) (w : D m=0)
    (i : p*t=k^2-z*offset k l m t) (j : q*z*t=l^2*z-offset k l m t) :
    (t^2*D p= -t*offset k l m t*D z+left k l z t*D t) ∧
    (t^2*z^2*D q= t*offset k l m t*D z+z*right k l z t*D t) ∧
    (t^2*(D p+z^2*D q)= -jac k l z t*D t) := by
  have a := congrArg D i
  have b := congrArg D j
  unfold offset at a b i j
  simp only [map_add,map_sub,map_neg,dprod,dn,dsq,u,v,w] at a b
  unfold offset left right jac
  constructor
  · linear_combination t*a-D t*i
  constructor
  · linear_combination z*t*b-(z*D t+t*D z)*j
  linear_combination t*a-D t*i+z*t*b-(z*D t+t*D z)*j

theorem Data.active (h : Data D E p q k l m z t) :
    D t≠0 ∧ E t≠0 ∧ jac k l z t≠0 ∧ offset k l m t≠0 := by
  obtain ⟨_,d,u⟩ := rates D h.dk h.dl h.dm h.first h.last
  obtain ⟨e,_,v⟩ := rates E h.ek h.el h.em h.first h.last
  rw [h.dq,mul_zero,add_zero] at u
  rw [h.ep,zero_add] at v
  have dt := (mul_ne_zero_iff.mp (show -jac k l z t*D t≠0 by
    rw [←u]; exact mul_ne_zero (pow_ne_zero 2 h.nt) h.dp))
  have et := (mul_ne_zero_iff.mp (show -jac k l z t*E t≠0 by
    rw [←v];exact mul_ne_zero (pow_ne_zero 2 h.nt) (mul_ne_zero (pow_ne_zero 2 h.nz) h.eq)))
  refine ⟨dt.2,et.2,neg_ne_zero.mp dt.1,?_⟩
  intro j
  have x : left k l z t=0 := by
    apply mul_right_cancel₀ et.2
    rw [zero_mul]
    rw [h.ep,j] at e
    linear_combination -e
  have y : z*right k l z t=0 := by
    apply mul_right_cancel₀ dt.2
    rw [zero_mul]
    rw [h.dq,j] at d
    linear_combination -d
  exact dt.1 (by rw [←jac_sum,x,y,add_zero])

theorem Data.log (h : Data D E p q k l m z t) :
    offset k l m t*jac k l z t*(D z/z/D p)=t*right k l z t := by
  obtain ⟨_,d,u⟩ := rates D h.dk h.dl h.dm h.first h.last
  rw [h.dq] at d u
  have p1 := h.dp
  have z1 := h.nz
  apply mul_left_cancel₀ h.nt
  field_simp
  linear_combination -jac k l z t*d - z*right k l z t*u

end Ratio

end Cross.Duo
