-- Witness checks. The general catalogue search is external.
-- Exact arithmetic and the stated response model. Physical inputs are external.
import PhysicsCAS.Mirror

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (2 : ℝ) ≤ (6 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  (2 : ℝ) ≠ 0

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  2*(1 : ℝ)*(2 : ℝ) = (2 : ℝ)*(2 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  |(2 : ℝ)| = (2 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

theorem constraints : ((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) :=
  ⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms MirrorLaw.enumerate
#print axioms MirrorLaw.classify
#print axioms MirrorLaw.blend
#print axioms MirrorLaw.wholeEdge
#print axioms MirrorLaw.chargeInterval
#print axioms MirrorLaw.larger
#print axioms MirrorLaw.harmonic
#print axioms MirrorLaw.fromSupport
#print axioms MirrorLaw.uniform
#print axioms MirrorLaw.every
#print axioms MirrorLaw.signs
#print axioms MirrorLaw.sourceGap
#print axioms MirrorLaw.pairGate
#print axioms MirrorLaw.twoSources
