-- Composed exclusions and calibration lower bounds after application of measurement gates.
-- Instrument and model compilation, existence of calibration witnesses and input data are external.
import PhysicsCAS.Hierarchy

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ (f : ℝ → ℝ) (d M : ℝ), HierarchyLaw.Envelope f d M →
    HierarchyLaw.Contrast f (12 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) →
    HierarchyLaw.Contrast f (8 : ℝ) (0 : ℝ) (-1 : ℝ) (-1 : ℝ) →
    HierarchyLaw.Contrast f (12 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) →
    (5 : ℝ) ≤ M

private theorem check0 : claim0 := by
  unfold claim0
  intro f d M  env c0 c1 c2
  rcases le_total 0 d with hd|hd
  · linarith only [hd, (HierarchyLaw.pair env c0).1 hd, (HierarchyLaw.pair env c1).1 hd]
  · linarith only [hd, (HierarchyLaw.pair env c2).2 hd]

def claim1 : Prop :=
  0 ≤ (5 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (x v : ℝ → ι → ℝ) (s : ι → ℝ) (H : ι → ι → ℝ) (a c r m d : ℝ),
    (∀ t i, HasDerivAt (fun z => x z i) (v t i) t) →
    (∀ t i, HasDerivAt (fun z => v z i) (-s i*x t i) t) →
    0 < a →
    a ≤ c →
    1 ≤ r →
    r*a ≤ (1 : ℝ)*c →
    2*Real.pi ≤ a*(10 : ℝ) →
    (∀ i, a^2 ≤ s i ∧ s i ≤ (r*a)^2) →
    BudgetLaw.Bounded H (1 : ℝ) →
    (∀ t, BudgetLaw.norm2 (v t)+BudgetLaw.stored s (x t) ≤ (1 : ℝ)) →
    (∀ t, HierarchyLaw.Split H (x t) a c (1 : ℝ) (1 : ℝ) (0 : ℝ)) →
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (12 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) →
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (8 : ℝ) (0 : ℝ) (-1 : ℝ) (-1 : ℝ) →
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (12 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) →
    False

private theorem check2 : claim2 := by
  unfold claim2
  intro ι instI x v s H a c r m d  hx hv ha hc hr hb ht hs hn hw hf p0 p1 p2
  have am : ∀ y, HierarchyLaw.Envelope (BudgetLaw.reading H x m d) d y → (5 : ℝ) ≤ y :=
    fun y env => check0 _ d y  env p0 p1 p2
  have bend : ∀ y, BudgetLaw.Smooth (BudgetLaw.reading H x m d) y → (0 : ℝ) ≤ y :=
    fun _ smooth => HierarchyLaw.flat smooth
  exact HierarchyLaw.turn (k := (1 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) m d hx hv
    ha hc hr hb (by norm_num) ht hs hn hw hf am bend

def claim3 : Prop :=
  1 ≤ (1 : ℝ) ∧ ((1 : ℝ)=1 ∨ (1+(1 : ℝ)^2)*(1 : ℝ) ≤ 2*(1 : ℝ)*(0 : ℝ))

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  (1 : ℝ)*(9934588265796101/500000000000000 : ℝ)^2*((1 : ℝ)+(0 : ℝ)*(1 : ℝ)) ≤ 8*3.14159265358979323846^2*(5 : ℝ)*(1 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  ∀ (f : ℝ → ℝ) (d J : ℝ), 0 ≤ J → HierarchyLaw.Envelope f d (31250000000000000000000000000000000000000/24674011002723396547044705332232836057929 : ℝ) →
    HierarchyLaw.Contrast f (12 : ℝ) J (1 : ℝ) (1 : ℝ) →
    HierarchyLaw.Contrast f (8 : ℝ) J (-1 : ℝ) (-1 : ℝ) →
    HierarchyLaw.Contrast f (4 : ℝ) (0 : ℝ) (2 : ℝ) (2 : ℝ) →
    (184240110027233965470447053322328360579290/24674011002723396547044705332232836057929 : ℝ) ≤ J

private theorem check5 : claim5 := by
  unfold claim5
  intro f d J hj env c0 c1 c2
  rcases le_total 0 d with hd|hd
  · linarith only [hj, hd, (HierarchyLaw.pair env c0).1 hd, (HierarchyLaw.pair env c1).1 hd]
  · linarith only [hj, hd, (HierarchyLaw.pair env c2).2 hd]

theorem constraints : ((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) :=
  ⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms HierarchyLaw.pair
#print axioms HierarchyLaw.nonnegative
#print axioms HierarchyLaw.scale
#print axioms HierarchyLaw.cross
#print axioms HierarchyLaw.expand
#print axioms HierarchyLaw.amplitude
#print axioms HierarchyLaw.ratio
#print axioms HierarchyLaw.necessary
#print axioms HierarchyLaw.oscillator
#print axioms HierarchyLaw.combined
#print axioms HierarchyLaw.blocks
#print axioms HierarchyLaw.turn
#print axioms HierarchyLaw.flat
#print axioms HierarchyLaw.zero
#print axioms BudgetLaw.harmonicFamily
#print axioms BudgetLaw.across
