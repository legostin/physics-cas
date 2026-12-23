-- Algebra after compilation. Root isolation and differential geometry are external.
import PhysicsCAS.Extend

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  6 ≤ 12*(21/320 : ℝ)/((21/20 : ℝ)*(1/2 : ℝ)^4)-6*(21/320 : ℝ)/((21/20 : ℝ)*(254737/454712 : ℝ)^4)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

theorem constraints : claim0 :=
  check0

end Generated
#print axioms Generated.constraints
#print axioms Extend.invisible
#print axioms Extend.margin
#print axioms Extend.tangent
#print axioms Extend.charges
#print axioms Extend.evenObstruction
#print axioms Extend.interval
#print axioms Extend.horizon
#print axioms Extend.gap
#print axioms Extend.fast
#print axioms Extend.angular
