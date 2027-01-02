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
    (speed : D k=((2 : K) * k))
    (side : E k=0)
    (growth : D w=((-1 : K))*w)
    (nw : w≠0)
    (size : w*o=t^1)
    (balance : D t=E f)
    (guarded : ((1 : K))≠0)
    (eq0 : (k^3 + k)=0) :
    (k)=0 := by
  by_contra escape
  have c0 : (k) ≠ 0 := by
    intro e
    apply escape
    rw [show (k)=(k)*((1 : K)) by ring,e,zero_mul]
  have c1 : (k^2 + (1 : K)) ≠ 0 := by
    refine Cross.Trace.regular (D:=D) (x:=k) (r:=((2 : K))) (b:=((-1 : K) * k)) (c:=((2 : K)))
      [((1 : K)),((0 : K)),((1 : K))] ((1 : K)) (by simp) (by norm_num) ?_ ?_ speed (by ring) (by norm_num)
    · simp [frozen,dn]
    · simp only [val]; ring
  have fluxpoly : (k^3 + k)=0 := by
    linear_combination ((1 : K)) * eq0
  have nz0 : (k^3 + k) ≠ 0 := ne_of_eq_of_ne (by ring) (mul_ne_zero (mul_ne_zero (by norm_num : ((1 : K)) ≠ 0) (pow_ne_zero 1 c0)) (pow_ne_zero 1 c1))
  exact nz0 fluxpoly

end Generated

#print axioms Generated.constraints
#print axioms Cross.Trace.criterion
