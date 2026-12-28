-- Real scalar consequences for a compiled test. Data, trigonometric intervals,
-- subdivision and checking the individual integer matrices remain external.
import PhysicsCAS.Mixing

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (-1178315625000/2583581247721 : ℝ)^2+(2299231252279/2583581247721 : ℝ)^2 = 1

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  (314159265358979323847/50000000000000000000 : ℝ)^2*(((2168992599/100000000 : ℝ)^2+(-530077847/100000000 : ℝ)^2)/(638457639/100000 : ℝ)^2+((30636413/100000000 : ℝ)^2+(-324687/6250000 : ℝ)^2)/(27289561/250000 : ℝ)^2) = (37491073958801539859059373383088729375037388962349241274093889439165819849/46702907357534028056994685411914000000000000000000000000000000000000000000000 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  (37491073958801539859059373383088729375037388962349241274093889439165819849/46702907357534028056994685411914000000000000000000000000000000000000000000000 : ℝ) ≤ (55047444140822269025762110922068876434834071204000073/68569578455872927856445312500000000000000000000000000000 : ℝ) ∧ (638457639/100000 : ℝ) ≤ (638457639/100000 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

theorem constraints : (claim0 ∧ (claim1 ∧ claim2)) :=
  ⟨check0, ⟨check1, check2⟩⟩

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
