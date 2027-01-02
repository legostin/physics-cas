module

public import PhysicsCAS.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
public section
namespace Generated
open Cross Cross.Separate

theorem constraints {K : Type*} [Field K] [CharZero K]
    (D E : Op K)
    (k x0 w t f o : K)
    (flux : f=(x0))
    (obs : o=(k))
    (speed : D k=((0 : K)))
    (side : E k=0)
    (growth : D w=((1 : K))*w)
    (nw : w≠0)
    (size : w*o=t^1)
    (balance : D t=E f)
    (guarded : ((1 : K))≠0)
    (eq0 : (k * x0 + (-1 : K))=0) :
    (k)=0 := by
  by_contra escape
  have c0 : (k) ≠ 0 := by
    intro e
    apply escape
    rw [show (k)=(k)*((1 : K)) by ring,e,zero_mul]
  have fluxpoly : (k * f + (-1 : K))=0 := by
    rewrite [flux]
    linear_combination ((1 : K)) * eq0
  have obspoly : ((-1 : K) * k + o)=0 := by
    rewrite [obs]
    ring
  have nz0 : ((-1 : K)) ≠ 0 := ne_of_eq_of_ne (by ring) (by norm_num : ((-1 : K)) ≠ 0)
  have fixed : E f=0 := by
    refine Cross.Trace.locked [((-1 : K)),(k)] ((-1 : K)) (by simp) ?_ ?_ ?_
    · exact ne_of_eq_of_ne (by ring) nz0
    · simp [frozen,side,dn,dprod]
    · simp only [val]; linear_combination fluxpoly
  have fall := Cross.Trace.conserved nw growth size balance fixed
  have nz1 : ((1 : K)) ≠ 0 := ne_of_eq_of_ne (by ring) (by norm_num : ((1 : K)) ≠ 0)
  have nz2 : (k) ≠ 0 := ne_of_eq_of_ne (by ring) (mul_ne_zero (by norm_num : ((1 : K)) ≠ 0) (pow_ne_zero 1 c0))
  have r0 : ((-1 : K) * k + o) ≠ 0 := by
    refine Cross.Trace.remove D (q:=((-1 : K) * o)) (r:=((-1 : K))) (b:=((-1 : K))) (c:=(k)) ?_ (by ring) nz2
    simp only [dprod,map_add,map_neg,map_sub,map_zero,Derivation.map_one_eq_zero,dn,speed,fall]; ring
  apply (mul_ne_zero nz1 (pow_ne_zero 1 r0))
  linear_combination obspoly

end Generated

#print axioms Generated.constraints
#print axioms Cross.Trace.criterion
