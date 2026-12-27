-- Interval heights, response factors and physical inputs are external.
-- Each surviving window may have its own unknown time origin.
import PhysicsCAS.Budget

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ (f : ℝ → ℝ) (W : ℝ), BudgetLaw.Smooth f W →
      BudgetLaw.Window f (186749/10000 : ℝ) (103551/10000 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (711/10 : ℝ) (717/10 : ℝ) →
      (503767/22227000 : ℝ) ≤ W

private theorem check0 : claim0 := by
  unfold claim0
  intro f W s c0
  exact BudgetLaw.across s c0 (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])

def claim1 : Prop :=
  ∀ (f : ℝ → ℝ) (W : ℝ) (b0 : ℕ), BudgetLaw.Smooth f W →
      (b0 ∉ ([9, 11, 33] : List ℕ) →
        BudgetLaw.Window f (186749/10000 : ℝ) (103551/10000 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (711/10 : ℝ) (717/10 : ℝ)) →
      (b0 ∉ ([14, 35, 78] : List ℕ) →
        BudgetLaw.Window (fun t => -f t) (-12099/1250 : ℝ) (110363/5000 : ℝ) (0 : ℝ) (1/5 : ℝ) (769/10 : ℝ) (387/5 : ℝ) (2311/10 : ℝ) (1158/5 : ℝ)) →
      (752293/5280143050 : ℝ) ≤ W

private theorem check1 : claim1 := by
  unfold claim1
  intro f W b0 s c0 c1
  have free : (b0 ∉ ([9, 11, 33] : List ℕ)) ∨
      (b0 ∉ ([14, 35, 78] : List ℕ)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    omega
  rcases free with h|h
  · exact BudgetLaw.across s (c0 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across (BudgetLaw.reverse s) (c1 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])

def claim2 : Prop :=
  (0 : ℝ) / (8990909627454849/1000000000000000 : ℝ) = (0 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

theorem constraints : (claim0 ∧ (claim1 ∧ claim2)) :=
  ⟨check0, ⟨check1, check2⟩⟩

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
