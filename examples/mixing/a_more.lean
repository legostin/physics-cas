-- Real scalar consequences for a compiled test. Data, trigonometric intervals,
-- subdivision and checking the individual integer matrices remain external.
import PhysicsCAS.Mixing

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (34255260000000/102933557094169 : ℝ)^2+(97066442905831/102933557094169 : ℝ)^2 = 1

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  (314159265358979323847/50000000000000000000 : ℝ)^2*(((221986599/10000000 : ℝ)^2+(31836849/2500000 : ℝ)^2)/(7600 : ℝ)^2+((3464331/10000000 : ℝ)^2+(-2041779/10000000 : ℝ)^2)/(67040083/500000 : ℝ)^2) = (52097900153573737437476996889673289562640874290446273635939297733955073817/64898742201661077160000000000000000000000000000000000000000000000000000000000 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  (52097900153573737437476996889673289562640874290446273635939297733955073817/64898742201661077160000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (55047444140822269025762110922068876434834071204000073/68569578455872927856445312500000000000000000000000000000 : ℝ) ∧ (7600 : ℝ) ≤ (7600 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  0 ≤ (70152041282996011860546103468527559708533080984431188274863421329077241783695062807827873477594687/3001422600977543021872521150464000000000000000000000000000000000000000000000000000000000000000000 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  0 ≤ (102518130093722993144928116264009217248128032859880694473770791961695176053255565270450861298352183/16929899358638953607749689614336000000000000000000000000000000000000000000000000000000000000000000 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  0 ≤ (20138115158476262786160809379901485555448096992764098597402749883081860903574688225340945069647589423/1083513558952893030895980135317504000000000000000000000000000000000000000000000000000000000000000000 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  0 ≤ (673217163242241475404770475480155468891092583068451570766790765496416677129328707927517210129830327/4334054235811572123583920541270016000000000000000000000000000000000000000000000000000000000000000000 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

theorem constraints : ((claim0 ∧ (claim1 ∧ claim2)) ∧ ((claim3 ∧ claim4) ∧ (claim5 ∧ claim6))) :=
  ⟨⟨check0, ⟨check1, check2⟩⟩, ⟨⟨check3, check4⟩, ⟨check5, check6⟩⟩⟩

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
