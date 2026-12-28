-- Real scalar consequences for a compiled test. Data, trigonometric intervals,
-- subdivision and checking the individual integer matrices remain external.
import PhysicsCAS.Mixing

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (1/100 : ℝ)^2 ≥ (1775280684094694418047207004988987019618662652371424953190288320181568728160344094117766725473494545657490558920461761/1525878906250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

theorem constraints : claim0 :=
  check0

end Generated
#print axioms Generated.constraints
#print axioms MixingLaw.binary
#print axioms MixingLaw.complete
#print axioms MixingLaw.schur
#print axioms MixingLaw.disk
#print axioms MixingLaw.direction
#print axioms MixingLaw.polygon
#print axioms MixingLaw.chord
#print axioms MixingLaw.endpoint
#print axioms MixingLaw.speed
#print axioms MixingLaw.velocity
#print axioms MixingLaw.crossBound
#print axioms MixingLaw.product
#print axioms MixingLaw.box
#print axioms MixingLaw.absorb
#print axioms MixingLaw.separate
#print axioms MixingLaw.spectral
#print axioms MixingLaw.tangent
#print axioms BudgetLaw.harmonicFamily
#print axioms HierarchyLaw.ratio
