module

public import PhysicsCAS.DuoRatio
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 4000000
@[expose] public section
noncomputable section
namespace Cross.Duo

variable {K : Type*} [Field K] [CharZero K]

namespace Ratio

/-! A factored compatibility identity. The proof keeps the
Jacobian and all potentially zero factors until they are justified. -/

variable {D E : Op K} {p q k l m z t a c : K}

theorem cross_mul {A B C : K} (e : A*C=B) (n : E C=0) :
    E B*A-B*E A=0 := by
  have m := congrArg E e
  rw [dprod,n] at m
  linear_combination E A*e - A*m

theorem Data.factor (h : Data D E p q k l m z t) :
    (3*t-m)*(k-l*z)*(k+l*z)=0 := by
  have eq := cross_mul h.log (ddiv E h.separate h.independent)
  have v := (rates E h.ek h.el h.em h.first h.last).1
  rw [h.ep] at v
  have e := h.active.2.1
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show (4:K)≠0 by norm_num)
    (pow_ne_zero 3 h.nt)) e)
  rw [mul_zero]
  unfold jac right offset at eq
  unfold offset left at v
  simp only [map_add,map_sub,map_neg,dn,dsq,dprod,h.ek,h.el,h.em] at eq
  linear_combination -eq + (2*(-l^2*z+k*l-2*t^2)^2-l^2*((k-l*z)^2+4*t^2*z))*v

theorem Data.changes (h : Data D E p q k l m z t) :
    D z≠0 ∨ E z≠0 := by
  by_contra! r
  have e := (rates E h.ek h.el h.em h.first h.last).1
  have d := (rates D h.dk h.dl h.dm h.first h.last).2.1
  rw [h.ep,r.2,mul_zero,mul_zero,zero_add] at e
  rw [h.dq,r.1,mul_zero,mul_zero,zero_add] at d
  obtain ⟨dt,et,g,_⟩ := h.active
  have x := (mul_eq_zero.mp e.symm).resolve_right et
  have y := (mul_eq_zero.mp d.symm).resolve_right dt
  exact (neg_ne_zero.mpr g) (by rw [←jac_sum,x,y,add_zero])

theorem Data.odd (h : Data D E p q k l m z t) : k=0 ∧ l=0 := by
  have u : 3*t-m≠0 := by
    intro f
    have a := congrArg E f
    rw [map_sub,dprod,dn,h.em,map_zero] at a
    exact h.active.2.1 (by linear_combination a/3)
  have m1 := (mul_eq_zero.mp (show (3*t-m)*((k-l*z)*(k+l*z))=0 by
    rw [←mul_assoc,h.factor])).resolve_left u
  have both : k=l*z ∨ k= -(l*z) := by
    rcases mul_eq_zero.mp m1 with a|a
    · exact .inl (sub_eq_zero.mp a)
    exact .inr (eq_neg_of_add_eq_zero_left a)
  have w (L : Op K) (p : L k=0) (q : L l=0) (r : L z≠0) : l=0 := by
    apply mul_right_cancel₀ r
    rw [zero_mul]
    rcases both with a|a
    · have k1 := congrArg L a
      rw [p,dprod,q] at k1
      linear_combination -k1
    have k1 := congrArg L a
    rw [p,map_neg,dprod,q] at k1
    linear_combination k1
  have j := h.changes.elim (w D h.dk h.dl) (w E h.ek h.el)
  refine ⟨?_,j⟩
  rcases both with e|e <;> simp [e,j]

end Ratio

end Cross.Duo
