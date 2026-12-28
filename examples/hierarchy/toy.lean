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

theorem constraints : (claim0 ∧ claim1) :=
  ⟨check0, check1⟩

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
