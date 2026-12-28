-- Real scalar consequences for a compiled test. Data, trigonometric intervals,
-- subdivision and checking the individual integer matrices remain external.
import PhysicsCAS.Mixing

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (137696250000/402759564649 : ℝ)^2+(378490435351/402759564649 : ℝ)^2 = 1

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  (314159265358979323847/50000000000000000000 : ℝ)^2*(((122399071/5000000 : ℝ)^2+(15387049/2000000 : ℝ)^2)/(7600 : ℝ)^2+((3705931/10000000 : ℝ)^2+(-1934957/10000000 : ℝ)^2)/(87417/625 : ℝ)^2) = (88581483069832569751366729783051177403711409882560095022355803272589/110346608477160000000000000000000000000000000000000000000000000000000000 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  0 ≤ (91060435315290772060575814113067009591021594676376816885146835005982152438333579109379/2079511061180177940480000000000000000000000000000000000000000000000000000000000000000 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  0 ≤ (92274182342426300026877964906835969591021594676376816885146835005982152438333579109379/5213218701986418309120000000000000000000000000000000000000000000000000000000000000000 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  0 ≤ (101521566080118234970369695678757405513650423583803336132242675718164558639878463348861491/3002813972344176946053120000000000000000000000000000000000000000000000000000000000000000 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  0 < (237960720268888189899255385733708715808191353790798135629631373057259589223039247865999259/12011255889376707784212480000000000000000000000000000000000000000000000000000000000000000 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

theorem constraints : ((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) :=
  ⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩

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
