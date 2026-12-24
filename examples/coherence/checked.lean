-- Identities for arbitrary source strengths, ambiguity witnesses and compiled LP facts.
-- Matrix construction, generic ranks, plan search and projection assembly are external.
import PhysicsCAS.Coherence

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ x0 x1 x2 g0 g1 g2 : ℝ, (30989888596532658515625 : ℝ) * (g2 * ((-534659/100000 : ℝ) * x0 + (-101977/100000 : ℝ) * x1 + (-11/540 : ℝ) * x2)) * (g0 * ((-722659/100000 : ℝ) * x0 + (-156357/100000 : ℝ) * x1 + (-176/21555 : ℝ) * x2)) * (g1 * ((-534659/100000 : ℝ) * x0 + (-101977/100000 : ℝ) * x1 + (-11/540 : ℝ) * x2)) + (-27749971936389074646875 : ℝ) * (g2 * ((-534659/100000 : ℝ) * x0 + (-101977/100000 : ℝ) * x1 + (-11/540 : ℝ) * x2)) * (g0 * ((-722659/100000 : ℝ) * x0 + (-156357/100000 : ℝ) * x1 + (-176/21555 : ℝ) * x2)) * (g1 * ((-722659/100000 : ℝ) * x0 + (-156357/100000 : ℝ) * x1 + (-176/21555 : ℝ) * x2)) + (12959451389472112656250 : ℝ) * (g2 * ((-534659/100000 : ℝ) * x0 + (-101977/100000 : ℝ) * x1 + (-11/540 : ℝ) * x2)) * (g1 * ((-722659/100000 : ℝ) * x0 + (-156357/100000 : ℝ) * x1 + (-176/21555 : ℝ) * x2)) * (g0 * ((-6722399/2500000 : ℝ) * x0 + (-4839559/2500000 : ℝ) * x1 + (45854907049919/1468409530707000 : ℝ) * x2)) + (-13300746916299150950692 : ℝ) * (g0 * ((-722659/100000 : ℝ) * x0 + (-156357/100000 : ℝ) * x1 + (-176/21555 : ℝ) * x2)) * (g1 * ((-534659/100000 : ℝ) * x0 + (-101977/100000 : ℝ) * x1 + (-11/540 : ℝ) * x2)) * (g2 * ((-1 : ℝ) * x1)) = 0

private theorem check0 : claim0 := by
  unfold claim0
  intro x0 x1 x2 g0 g1 g2
  ring

def claim1 : Prop :=
  (0 : ℝ) ≤ (210 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  (-534659/100000 : ℝ) * (101977/534659 : ℝ) + (-101977/100000 : ℝ) * (-1 : ℝ) ≤ (0 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  (534659/100000 : ℝ) * (101977/534659 : ℝ) + (101977/100000 : ℝ) * (-1 : ℝ) ≤ (0 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  (1 : ℝ) * (-1 : ℝ) ≤ (-1 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  (0 : ℝ) ≤ (390 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  (0 : ℝ) ≤ (330 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (0 : ℝ) ≤ (61/10 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (0 : ℝ) ≤ (91/10 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  (0 : ℝ) ≤ (4 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (0 : ℝ) ≤ (32/5 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  (0 : ℝ) ≤ (41/10 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  (0 : ℝ) ≤ (83/10 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (-210 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  (-1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  (-1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, (1 : ℝ) * z4 ≤ (1 : ℝ) →
  (1 : ℝ) * z4 ≤ (1 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  intro z0 z1 z2 z3 z4 h0
  linear_combination (1 : ℝ) * h0

def claim19 : Prop :=
  (534659/100000 : ℝ) * (-101977/534659 : ℝ) + (101977/100000 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  (-534659/100000 : ℝ) * (-101977/534659 : ℝ) + (-101977/100000 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  (0 : ℝ) ≤ (0 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  (0 : ℝ) ≤ (36000 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  (0 : ℝ) ≤ (8000 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

theorem constraints : ((((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ (claim9 ∧ (claim10 ∧ claim11)))) ∧ (((claim12 ∧ (claim13 ∧ claim14)) ∧ (claim15 ∧ (claim16 ∧ claim17))) ∧ ((claim18 ∧ (claim19 ∧ claim20)) ∧ (claim21 ∧ (claim22 ∧ claim23))))) :=
  ⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨check9, ⟨check10, check11⟩⟩⟩⟩, ⟨⟨⟨check12, ⟨check13, check14⟩⟩, ⟨check15, ⟨check16, check17⟩⟩⟩, ⟨⟨check18, ⟨check19, check20⟩⟩, ⟨check21, ⟨check22, check23⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Coherence.perspective
#print axioms Coherence.perturb
#print axioms Coherence.infer
#print axioms Coherence.mix
#print axioms Coherence.triangle
#print axioms Coherence.two_worlds
#print axioms Coherence.composition
#print axioms Campaign.error
