-- Composed exclusions and calibration lower bounds after application of measurement gates.
-- Instrument and model compilation, existence of calibration witnesses and input data are external.
import PhysicsCAS.Hierarchy

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  0 ≤ (0 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  1 ≤ (1 : ℝ) ∧ ((1 : ℝ)=1 ∨ (1+(1 : ℝ)^2)*(1 : ℝ) ≤ 2*(1 : ℝ)*(0 : ℝ))

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  (1 : ℝ)*(0 : ℝ)^2*((1 : ℝ)+(0 : ℝ)*(1 : ℝ)) ≤ 8*3.14159265358979323846^2*(0 : ℝ)*(1 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  ∀ (f : ℝ → ℝ) (d J : ℝ), 0 ≤ J → HierarchyLaw.Envelope f d (31250000000000000000000000000000000000000/24674011002723396547044705332232836057929 : ℝ) →
    HierarchyLaw.Contrast f (12 : ℝ) J (1 : ℝ) (1 : ℝ) →
    HierarchyLaw.Contrast f (8 : ℝ) J (-1 : ℝ) (-1 : ℝ) →
    HierarchyLaw.Contrast f (4 : ℝ) (0 : ℝ) (2 : ℝ) (2 : ℝ) →
    (184240110027233965470447053322328360579290/24674011002723396547044705332232836057929 : ℝ) ≤ J

private theorem check3 : claim3 := by
  unfold claim3
  intro f d J hj env c0 c1 c2
  rcases le_total 0 d with hd|hd
  · linarith only [hj, hd, (HierarchyLaw.pair env c0).1 hd, (HierarchyLaw.pair env c1).1 hd]
  · linarith only [hj, hd, (HierarchyLaw.pair env c2).2 hd]

theorem constraints : ((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) :=
  ⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩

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
