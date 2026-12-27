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
  (895088175637538207065277099609375000000000000000000000000/22023711736525018325511163562128827431198375197953929130471 : ℝ) * (12245133456291924904297977436107332853/1371391569117458557128906250000000000000 : ℝ) * (4 : ℝ) * (1 : ℝ) = (18275210000000000000/12589979742234652509549 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  BudgetLaw.factor 1 (176265860753386641554224965809208264051702053977238601272205983059726958708969627783/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ) * (4 : ℝ) * (12245133456291924904297977436107332853/137139156911745855712890625000000000000000 : ℝ) ≤ (18275210000000000000/12589979742234652509549 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num [BudgetLaw.factor]

def claim4 : Prop :=
  BudgetLaw.factor 1 (1 : ℝ) * (4 : ℝ) * (110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ) < (1827521/140030100 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num [BudgetLaw.factor]

def claim5 : Prop :=
  ∀ (ι : Type) [Fintype ι] (x v : ℝ → ι → ℝ) (s : ι → ℝ)
    (H : ι → ι → ℝ) (a b : ℝ) (y d : ℝ),
    (∀ t i, HasDerivAt (fun z => x z i) (v t i) t) →
    (∀ t i, HasDerivAt (fun z => v z i) (-s i*x t i) t) →
    (∀ t, BudgetLaw.norm2 (v t) + BudgetLaw.stored s (x t) ≤ (12245133456291924904297977436107332853/137139156911745855712890625000000000000000 : ℝ)) →
    0 < a →
    a ≤ b →
    b ≤ (1 : ℝ) * a →
    (∀ i, a^2 ≤ s i ∧ s i ≤ b^2) →
    BudgetLaw.Bounded H (8990909627454849/250000000000000 : ℝ) →
    BudgetLaw.Window (BudgetLaw.reading H x y d) (13019/1000 : ℝ) (947/200 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (711/10 : ℝ) (717/10 : ℝ) →
    False

private theorem check5 : claim5 := by
  unfold claim5
  intro ι instI x v s H a b y d  hx hv hw ha hb hr hs hH c0
  have data : ∀ K, BudgetLaw.Smooth (BudgetLaw.reading H x y d) K → (1827521/140030100 : ℝ) ≤ K :=
    fun K h => check0 _ K  h c0
  have z := BudgetLaw.harmonicFamily y d hx hv ha (ha.trans_le hb) (by norm_num) hs hH hw
  exact BudgetLaw.noSignal (U := (12245133456291924904297977436107332853/137139156911745855712890625000000000000000 : ℝ)) ha hb hr (by norm_num) (by norm_num) le_rfl z data
    (by norm_num [BudgetLaw.factor])

def claim6 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x v : ℝ → ι → ℝ) (s : ι → ℝ)
    (e : ι → ℝ) (y d : ℝ),
    (∀ t i, HasDerivAt (fun z => x z i) (v t i) t) →
    (∀ t i, HasDerivAt (fun z => v z i) (-s i*x t i) t) →
    (∀ t, BudgetLaw.norm2 (v t) + BudgetLaw.stored s (x t) ≤ (12245133456291924904297977436107332853/137139156911745855712890625000000000000000 : ℝ)) →
    (∀ i, 0 ≤ s i) →
    (∀ i, |e i| ≤ (8990909627454849/250000000000000 : ℝ)) →
    BudgetLaw.Window (BudgetLaw.reading (BudgetLaw.diag e) x y d) (13019/1000 : ℝ) (947/200 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (711/10 : ℝ) (717/10 : ℝ) →
    False

private theorem check6 : claim6 := by
  unfold claim6
  intro ι instI instD x v s e y d  hx hv hw hs he c0
  have data : ∀ K, BudgetLaw.Smooth (BudgetLaw.reading (BudgetLaw.diag e) x y d) K → (1827521/140030100 : ℝ) ≤ K :=
    fun K h => check0 _ K  h c0
  have z := BudgetLaw.independentFamily y d hx hv hs (by norm_num) he hw
  have u := data _ z
  norm_num at u

theorem constraints : ((claim0 ∧ (claim1 ∧ claim2)) ∧ ((claim3 ∧ claim4) ∧ (claim5 ∧ claim6))) :=
  ⟨⟨check0, ⟨check1, check2⟩⟩, ⟨⟨check3, check4⟩, ⟨check5, check6⟩⟩⟩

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
