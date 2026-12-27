-- Interval heights, response factors and physical inputs are external.
-- Each surviving window may have its own unknown time origin.
import PhysicsCAS.Budget

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ (f : ℝ → ℝ) (W : ℝ), BudgetLaw.Smooth f W →
      BudgetLaw.Window f (60827/2500 : ℝ) (7741/2500 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (537/10 : ℝ) (541/10 : ℝ) →
      (8222417/238986750 : ℝ) ≤ W

private theorem check0 : claim0 := by
  unfold claim0
  intro f W s c0
  exact BudgetLaw.across s c0 (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])

def claim1 : Prop :=
  ∀ (f : ℝ → ℝ) (W : ℝ) (b0 : ℕ), BudgetLaw.Smooth f W →
      (b0 ∉ ([9, 11, 22] : List ℕ) →
        BudgetLaw.Window f (60827/2500 : ℝ) (7741/2500 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (537/10 : ℝ) (541/10 : ℝ)) →
      (b0 ∉ ([8, 11, 33] : List ℕ) →
        BudgetLaw.Window f (33087/5000 : ℝ) (19969/1250 : ℝ) (0 : ℝ) (4/5 : ℝ) (236/5 : ℝ) (237/5 : ℝ) (359/5 : ℝ) (362/5 : ℝ)) →
      (b0 ∉ ([9, 14, 33] : List ℕ) →
        BudgetLaw.Window f (43997/5000 : ℝ) (2219/5000 : ℝ) (0 : ℝ) (9/10 : ℝ) (95/2 : ℝ) (477/10 : ℝ) (711/10 : ℝ) (717/10 : ℝ)) →
      (3872581/684018000 : ℝ) ≤ W

private theorem check1 : claim1 := by
  unfold claim1
  intro f W b0 s c0 c1 c2
  have free : (b0 ∉ ([9, 11, 22] : List ℕ)) ∨
      (b0 ∉ ([8, 11, 33] : List ℕ)) ∨
      (b0 ∉ ([9, 14, 33] : List ℕ)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    omega
  rcases free with h|h|h
  · exact BudgetLaw.across s (c0 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c1 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c2 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])

def claim2 : Prop :=
  ∀ (f : ℝ → ℝ) (W : ℝ) (b0 b1 : ℕ), BudgetLaw.Smooth f W →
      (b0 ∉ ([8, 11, 22] : List ℕ) ∧ b1 ∉ ([8, 11, 22] : List ℕ) →
        BudgetLaw.Window f (33087/5000 : ℝ) (7741/2500 : ℝ) (0 : ℝ) (4/5 : ℝ) (236/5 : ℝ) (237/5 : ℝ) (272/5 : ℝ) (274/5 : ℝ)) →
      (b0 ∉ ([9, 13, 33] : List ℕ) ∧ b1 ∉ ([9, 13, 33] : List ℕ) →
        BudgetLaw.Window f (20619/2500 : ℝ) (-27/250 : ℝ) (0 : ℝ) (9/10 : ℝ) (473/10 : ℝ) (95/2 : ℝ) (711/10 : ℝ) (717/10 : ℝ)) →
      (b0 ∉ ([9, 14, 35] : List ℕ) ∧ b1 ∉ ([9, 14, 35] : List ℕ) →
        BudgetLaw.Window f (43997/5000 : ℝ) (-9201/2500 : ℝ) (0 : ℝ) (9/10 : ℝ) (95/2 : ℝ) (477/10 : ℝ) (622/5 : ℝ) (1249/10 : ℝ)) →
      (b0 ∉ ([14, 33, 77] : List ℕ) ∧ b1 ∉ ([14, 33, 77] : List ℕ) →
        BudgetLaw.Window (fun t => -f t) (2219/5000 : ℝ) (3964/125 : ℝ) (0 : ℝ) (1/5 : ℝ) (118/5 : ℝ) (121/5 : ℝ) (2309/10 : ℝ) (1156/5 : ℝ)) →
      (859297/579086640 : ℝ) ≤ W

private theorem check2 : claim2 := by
  unfold claim2
  intro f W b0 b1 s c0 c1 c2 c3
  have free : (b0 ∉ ([8, 11, 22] : List ℕ) ∧ b1 ∉ ([8, 11, 22] : List ℕ)) ∨
      (b0 ∉ ([9, 13, 33] : List ℕ) ∧ b1 ∉ ([9, 13, 33] : List ℕ)) ∨
      (b0 ∉ ([9, 14, 35] : List ℕ) ∧ b1 ∉ ([9, 14, 35] : List ℕ)) ∨
      (b0 ∉ ([14, 33, 77] : List ℕ) ∧ b1 ∉ ([14, 33, 77] : List ℕ)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    omega
  rcases free with h|h|h|h
  · exact BudgetLaw.across s (c0 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c1 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c2 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across (BudgetLaw.reverse s) (c3 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])

def claim3 : Prop :=
  (859297/579086640 : ℝ) / (8990909627454849/1000000000000000 : ℝ) = (10741212500000000000/65081445583831003238967 : ℝ)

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
