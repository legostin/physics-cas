-- Real scalar consequences for a compiled test. Data, trigonometric intervals,
-- subdivision and checking the individual integer matrices remain external.
import PhysicsCAS.Mixing

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (30891220000000/102385668682721 : ℝ)^2+(97614331317279/102385668682721 : ℝ)^2 = 1

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  (314159265358979323847/50000000000000000000 : ℝ)^2*(((226468251/10000000 : ℝ)^2+(28562187/2500000 : ℝ)^2)/(7600 : ℝ)^2+((949179/2500000 : ℝ)^2+(-1858617/10000000 : ℝ)^2)/(139407517/1000000 : ℝ)^2) = (45056092171551609979411963967009767541251800327871204081988381616533067501/56126708339152074632000000000000000000000000000000000000000000000000000000000 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  (45056092171551609979411963967009767541251800327871204081988381616533067501/56126708339152074632000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ (55047444140822269025762110922068876434834071204000073/68569578455872927856445312500000000000000000000000000000 : ℝ) ∧ (7600 : ℝ) ≤ (7600 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  0 ≤ (108569741652536303060012266729551900843203920641196850767170141033658635531341744407508164059887211/2698870800192353630478183799193600000000000000000000000000000000000000000000000000000000000000000 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  0 ≤ (478952114275878108010864313963939438905500015370771656904531269302927719782075699667573476538984899/60893272429339978787664021969305600000000000000000000000000000000000000000000000000000000000000000 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  0 ≤ (113396058411684225371592077158351954790279232009593134055833004606805418196079782791571818787680334619/3897169435477758642410497406035558400000000000000000000000000000000000000000000000000000000000000000 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  0 ≤ (2516190391056164261343038760328107686239269563493481704640094786243782812122630940337878466840312131/15588677741911034569641989624142233600000000000000000000000000000000000000000000000000000000000000000 : ℝ)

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
