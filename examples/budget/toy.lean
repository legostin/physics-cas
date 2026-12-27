-- Interval heights, response factors and physical inputs are external.
-- Each surviving window may have its own unknown time origin.
import PhysicsCAS.Budget

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ (f : ℝ → ℝ) (W : ℝ), BudgetLaw.Smooth f W →
      BudgetLaw.Window f (2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) (2 : ℝ) (2 : ℝ) →
      (2 : ℝ) ≤ W

private theorem check0 : claim0 := by
  unfold claim0
  intro f W s c0
  exact BudgetLaw.across s c0 (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])

def claim1 : Prop :=
  ∀ (f : ℝ → ℝ) (W : ℝ) (b0 : ℕ), BudgetLaw.Smooth f W →
      (b0 ∉ ([0, 1, 2] : List ℕ) →
        BudgetLaw.Window f (2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) (2 : ℝ) (2 : ℝ)) →
      (b0 ∉ ([0, 1, 3] : List ℕ) →
        BudgetLaw.Window f (2 : ℝ) (2 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) (3 : ℝ) (3 : ℝ)) →
      (b0 ∉ ([0, 2, 3] : List ℕ) →
        BudgetLaw.Window f (2 : ℝ) (2 : ℝ) (0 : ℝ) (0 : ℝ) (2 : ℝ) (2 : ℝ) (3 : ℝ) (3 : ℝ)) →
      (b0 ∉ ([1, 2, 3] : List ℕ) →
        BudgetLaw.Window f (0 : ℝ) (2 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) (2 : ℝ) (2 : ℝ)) →
      (2 : ℝ) ≤ W

private theorem check1 : claim1 := by
  unfold claim1
  intro f W b0 s c0 c1 c2 c3
  have free : (b0 ∉ ([0, 1, 2] : List ℕ)) ∨
      (b0 ∉ ([0, 1, 3] : List ℕ)) ∨
      (b0 ∉ ([0, 2, 3] : List ℕ)) ∨
      (b0 ∉ ([1, 2, 3] : List ℕ)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    omega
  rcases free with h|h|h|h
  · exact BudgetLaw.across s (c0 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c1 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c2 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c3 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])

def claim2 : Prop :=
  ∀ (f : ℝ → ℝ) (W : ℝ) (b0 b1 : ℕ), BudgetLaw.Smooth f W →
      (b0 ∉ ([0, 1, 2] : List ℕ) ∧ b1 ∉ ([0, 1, 2] : List ℕ) →
        BudgetLaw.Window f (2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) (2 : ℝ) (2 : ℝ)) →
      (b0 ∉ ([0, 1, 3] : List ℕ) ∧ b1 ∉ ([0, 1, 3] : List ℕ) →
        BudgetLaw.Window f (2 : ℝ) (2 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) (3 : ℝ) (3 : ℝ)) →
      (b0 ∉ ([0, 1, 4] : List ℕ) ∧ b1 ∉ ([0, 1, 4] : List ℕ) →
        BudgetLaw.Window f (2 : ℝ) (6 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) (4 : ℝ) (4 : ℝ)) →
      (b0 ∉ ([0, 2, 3] : List ℕ) ∧ b1 ∉ ([0, 2, 3] : List ℕ) →
        BudgetLaw.Window f (2 : ℝ) (2 : ℝ) (0 : ℝ) (0 : ℝ) (2 : ℝ) (2 : ℝ) (3 : ℝ) (3 : ℝ)) →
      (b0 ∉ ([0, 2, 4] : List ℕ) ∧ b1 ∉ ([0, 2, 4] : List ℕ) →
        BudgetLaw.Window f (2 : ℝ) (6 : ℝ) (0 : ℝ) (0 : ℝ) (2 : ℝ) (2 : ℝ) (4 : ℝ) (4 : ℝ)) →
      (b0 ∉ ([0, 3, 4] : List ℕ) ∧ b1 ∉ ([0, 3, 4] : List ℕ) →
        BudgetLaw.Window f (0 : ℝ) (4 : ℝ) (0 : ℝ) (0 : ℝ) (3 : ℝ) (3 : ℝ) (4 : ℝ) (4 : ℝ)) →
      (b0 ∉ ([1, 2, 3] : List ℕ) ∧ b1 ∉ ([1, 2, 3] : List ℕ) →
        BudgetLaw.Window f (0 : ℝ) (2 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) (2 : ℝ) (2 : ℝ)) →
      (b0 ∉ ([1, 2, 4] : List ℕ) ∧ b1 ∉ ([1, 2, 4] : List ℕ) →
        BudgetLaw.Window f (0 : ℝ) (6 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) (3 : ℝ) (3 : ℝ)) →
      (b0 ∉ ([1, 3, 4] : List ℕ) ∧ b1 ∉ ([1, 3, 4] : List ℕ) →
        BudgetLaw.Window f (-2 : ℝ) (4 : ℝ) (0 : ℝ) (0 : ℝ) (2 : ℝ) (2 : ℝ) (3 : ℝ) (3 : ℝ)) →
      (b0 ∉ ([2, 3, 4] : List ℕ) ∧ b1 ∉ ([2, 3, 4] : List ℕ) →
        BudgetLaw.Window f (-2 : ℝ) (4 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) (2 : ℝ) (2 : ℝ)) →
      (2 : ℝ) ≤ W

private theorem check2 : claim2 := by
  unfold claim2
  intro f W b0 b1 s c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  have free : (b0 ∉ ([0, 1, 2] : List ℕ) ∧ b1 ∉ ([0, 1, 2] : List ℕ)) ∨
      (b0 ∉ ([0, 1, 3] : List ℕ) ∧ b1 ∉ ([0, 1, 3] : List ℕ)) ∨
      (b0 ∉ ([0, 1, 4] : List ℕ) ∧ b1 ∉ ([0, 1, 4] : List ℕ)) ∨
      (b0 ∉ ([0, 2, 3] : List ℕ) ∧ b1 ∉ ([0, 2, 3] : List ℕ)) ∨
      (b0 ∉ ([0, 2, 4] : List ℕ) ∧ b1 ∉ ([0, 2, 4] : List ℕ)) ∨
      (b0 ∉ ([0, 3, 4] : List ℕ) ∧ b1 ∉ ([0, 3, 4] : List ℕ)) ∨
      (b0 ∉ ([1, 2, 3] : List ℕ) ∧ b1 ∉ ([1, 2, 3] : List ℕ)) ∨
      (b0 ∉ ([1, 2, 4] : List ℕ) ∧ b1 ∉ ([1, 2, 4] : List ℕ)) ∨
      (b0 ∉ ([1, 3, 4] : List ℕ) ∧ b1 ∉ ([1, 3, 4] : List ℕ)) ∨
      (b0 ∉ ([2, 3, 4] : List ℕ) ∧ b1 ∉ ([2, 3, 4] : List ℕ)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    omega
  rcases free with h|h|h|h|h|h|h|h|h|h
  · exact BudgetLaw.across s (c0 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c1 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c2 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c3 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c4 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c5 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c6 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c7 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c8 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c9 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])

def claim3 : Prop :=
  (2 : ℝ) / (1 : ℝ) = (2 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

theorem constraints : ((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) :=
  ⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩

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
