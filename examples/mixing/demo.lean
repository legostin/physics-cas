-- Real scalar consequences for a compiled test. Data, trigonometric intervals,
-- subdivision and checking the individual integer matrices remain external.
import PhysicsCAS.Mixing

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (0 : ℝ)^2+(1 : ℝ)^2 = 1

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  (314159265358979323847/50000000000000000000 : ℝ)^2*(((1 : ℝ)^2+(0 : ℝ)^2)/(8 : ℝ)^2+((2 : ℝ)^2+(0 : ℝ)^2)/(4 : ℝ)^2) = (1677832748185190965209721377614038148949953/160000000000000000000000000000000000000000 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  (1677832748185190965209721377614038148949953/160000000000000000000000000000000000000000 : ℝ) ≤ (11 : ℝ) ∧ (8 : ℝ) ≤ (10 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  0 ≤ (1 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

theorem constraints : ((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) :=
  ⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩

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
