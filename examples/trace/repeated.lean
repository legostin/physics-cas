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
    (obs : o=(x0))
    (speed : D k=((0 : K)))
    (side : E k=0)
    (growth : D w=((1 : K))*w)
    (nw : w≠0)
    (size : w*o=t^1)
    (balance : D t=E f)
    (guarded : ((1 : K))≠0)
    (eq0 : (x0^4 + (-2 : K) * x0^3 + x0^2)=0) :
    E f=0 ∧ D o= -((1 : K))*o ∧ (o)=0 := by
  have fluxpoly : (f^4 + (-2 : K) * f^3 + f^2)=0 := by
    rewrite [flux]
    linear_combination ((1 : K)) * eq0
  have obspoly : (o^4 + (-2 : K) * o^3 + o^2)=0 := by
    rewrite [obs]
    linear_combination ((1 : K)) * eq0
  have nz0 : ((1 : K)) ≠ 0 := ne_of_eq_of_ne (by ring) (by norm_num : ((1 : K)) ≠ 0)
  have fixed : E f=0 := by
    refine Cross.Trace.locked [((0 : K)),((0 : K)),((1 : K)),((-2 : K)),((1 : K))] ((1 : K)) (by simp) ?_ ?_ ?_
    · exact ne_of_eq_of_ne (by ring) nz0
    · simp [frozen,side,dn,dprod]
    · simp only [val]; linear_combination fluxpoly
  have fall := Cross.Trace.conserved nw growth size balance fixed
  refine ⟨fixed,fall,?_⟩
  by_contra remaining
  have r0 : (o) ≠ 0 := by
    intro e
    apply remaining
    rw [show (o)=(o)*((1 : K)) by ring,e,zero_mul]
  have r1 : (o + (-1 : K)) ≠ 0 := by
    refine Cross.Trace.remove D (q:=((-1 : K) * o)) (r:=((-1 : K))) (b:=((-1 : K))) (c:=((1 : K))) ?_ (by ring) nz0
    simp only [dprod,map_add,map_neg,map_sub,map_zero,Derivation.map_one_eq_zero,dn,speed,fall]; ring
  apply (mul_ne_zero (mul_ne_zero nz0 (pow_ne_zero 2 r0)) (pow_ne_zero 2 r1))
  linear_combination obspoly

end Generated

#print axioms Generated.constraints
#print axioms Cross.Trace.criterion
