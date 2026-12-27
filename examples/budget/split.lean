-- Interval heights, response factors and physical inputs are external.
-- Each surviving window may have its own unknown time origin.
import PhysicsCAS.Budget

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ (f : ℝ → ℝ) (W : ℝ), BudgetLaw.Smooth f W →
      BudgetLaw.Window f (13019/1000 : ℝ) (947/200 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (711/10 : ℝ) (717/10 : ℝ) →
      (1827521/140030100 : ℝ) ≤ W

private theorem check0 : claim0 := by
  unfold claim0
  intro f W s c0
  exact BudgetLaw.across s c0 (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])

def claim1 : Prop :=
  (1827521/140030100 : ℝ) / (8990909627454849/1000000000000000 : ℝ) = (18275210000000000000/12589979742234652509549 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  (895088175637538207065277099609375000000000000000000000000/100330242355280639038439745116364658297681487012901232705479 : ℝ) * (12245133456291924904297977436107332853/1371391569117458557128906250000000000000 : ℝ) * (4 : ℝ) * (41/9 : ℝ) = (18275210000000000000/12589979742234652509549 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  BudgetLaw.factor 1 (176265860753386641554224965809208264051702053977238601272205983059726958708969627783/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ) * (4 : ℝ) * (12245133456291924904297977436107332853/137139156911745855712890625000000000000000 : ℝ) ≤ (18275210000000000000/12589979742234652509549 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num [BudgetLaw.factor]

def claim4 : Prop :=
  BudgetLaw.factor 1 (9 : ℝ) * (4 : ℝ) * (110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ) ≥ (1827521/140030100 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num [BudgetLaw.factor]

theorem constraints : ((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) :=
  ⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms BudgetLaw.secant
#print axioms BudgetLaw.box
#print axioms BudgetLaw.measured
#print axioms BudgetLaw.across
#print axioms BudgetLaw.energy
#print axioms BudgetLaw.harmonicFamily
#print axioms BudgetLaw.diagonal
#print axioms BudgetLaw.sharp
#print axioms BudgetLaw.mixedNorm
#print axioms BudgetLaw.waveRate
#print axioms BudgetLaw.waveMotion
#print axioms BudgetLaw.waveEnergy
#print axioms BudgetLaw.geometry
#print axioms BudgetLaw.localScale
#print axioms BudgetLaw.densitySI
#print axioms BudgetLaw.independentFamily
#print axioms BudgetLaw.ratio_mono
#print axioms BudgetLaw.noSignal
