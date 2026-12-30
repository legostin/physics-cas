-- Projection and conditional curvature bounds. The interval evaluation of the potential is external.
import PhysicsCAS.Flux

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

def claim0 : Prop :=
  FluxClass.available ⟨276,-116,-332,140,74048⟩ ∧ FluxClass.projects ⟨276,-116,-332,140,74048⟩ (-1) (1) (79858)

private theorem check0 : claim0 := by
  unfold claim0
  unfold FluxClass.available FluxClass.projects
  decide +kernel

def claim1 : Prop :=
  FluxClass.lift (-1) (1) (79858) (7) (-3) = ⟨276,-116,-332,140,74048⟩

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

theorem constraints : (claim0 ∧ claim1) :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms FluxClass.usable
#print axioms FluxClass.realizes
#print axioms FluxClass.inverse
#print axioms FluxClass.full
#print axioms FluxClass.onto
#print axioms FluxClass.unique
#print axioms FluxClass.determines
#print axioms FluxClass.defined
#print axioms FluxClass.small
#print axioms FluxClass.spacing
#print axioms FluxGraph.parity
#print axioms FluxGraph.residual
#print axioms FluxGraph.mixed
#print axioms FluxGraph.classification
#print axioms Flux.both
#print axioms Flux.reverse
#print axioms Flux.mirror_w
#print axioms Flux.opposite
#print axioms Flux.same
#print axioms Flux.emptySlope
#print axioms Flux.decreasing
#print axioms Flux.negativeSlope
#print axioms Flux.middle
#print axioms Minimum.growth
#print axioms Minimum.interval
#print axioms Minimum.isolate
#print axioms Minimum.transverse
#print axioms GramFloor.sum_eq
#print axioms GramFloor.gram
#print axioms GramFloor.small
#print axioms GramFloor.floor
#print axioms GramFloor.integer
