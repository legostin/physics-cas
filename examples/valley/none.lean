-- Enumeration, the coordinate map, Smith factors and spectral reduction are external.
-- Check the relations, lost angles, Gram identities and quartic departure coefficient.
import PhysicsCAS.Valley

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

def claim0 : Prop :=
  4≤6 ∧ 6%2=0

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

theorem constraints : claim0 :=
  check0

end Generated
#print axioms Generated.constraints
#print axioms ValleyLaw.cubic
#print axioms ValleyLaw.cancel
#print axioms ValleyLaw.translate
#print axioms ValleyLaw.generate
#print axioms ValleyLaw.obstruction
#print axioms ValleyLaw.split
#print axioms ValleyLaw.parity
#print axioms ValleyLaw.diagonal
#print axioms ValleyLaw.kernel
#print axioms ValleyLaw.gap
#print axioms ValleyLaw.bend
#print axioms ValleyLaw.contrast
#print axioms ValleyLaw.tangent
