-- Identities for arbitrary source strengths, ambiguity witnesses and compiled LP facts.
-- Matrix construction, generic ranks, plan search and projection assembly are external.
import PhysicsCAS.Coherence

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ x0 x1 g0 g1 : ℝ, (3613295000 : ℝ) * (g1 * ((-534659/100000 : ℝ) * x0 + (-101977/100000 : ℝ) * x1)) + (495154021 : ℝ) * (g1 * ((-1 : ℝ) * x1)) + (-2673295000 : ℝ) * (g1 * ((-722659/100000 : ℝ) * x0 + (-156357/100000 : ℝ) * x1)) = 0

private theorem check0 : claim0 := by
  unfold claim0
  intro x0 x1 g0 g1
  ring

def claim1 : Prop :=
  ∀ x0 x1 g0 g1 : ℝ, (336119950000 : ℝ) * (g1 * ((-534659/100000 : ℝ) * x0 + (-101977/100000 : ℝ) * x1)) * (g0 * ((-722659/100000 : ℝ) * x0 + (-156357/100000 : ℝ) * x1)) + (-903323750000 : ℝ) * (g1 * ((-534659/100000 : ℝ) * x0 + (-101977/100000 : ℝ) * x1)) * (g0 * ((-6722399/2500000 : ℝ) * x0 + (-4839559/2500000 : ℝ) * x1)) + (950991846279 : ℝ) * (g0 * ((-722659/100000 : ℝ) * x0 + (-156357/100000 : ℝ) * x1)) * (g1 * ((-1 : ℝ) * x1)) + (-123788505250 : ℝ) * (g1 * ((-1 : ℝ) * x1)) * (g0 * ((-6722399/2500000 : ℝ) * x0 + (-4839559/2500000 : ℝ) * x1)) = 0

private theorem check1 : claim1 := by
  unfold claim1
  intro x0 x1 g0 g1
  ring

def claim2 : Prop :=
  ∀ x0 x1 g0 g1 : ℝ, (336119950000 : ℝ) * (g1 * ((-534659/100000 : ℝ) * x0 + (-101977/100000 : ℝ) * x1)) + (950991846279 : ℝ) * (g1 * ((-1 : ℝ) * x1)) + (-668323750000 : ℝ) * (g1 * ((-6722399/2500000 : ℝ) * x0 + (-4839559/2500000 : ℝ) * x1)) = 0

private theorem check2 : claim2 := by
  unfold claim2
  intro x0 x1 g0 g1
  ring

def claim3 : Prop :=
  (-534659/100000 : ℝ) * (643466750000/495154021 : ℝ) + (-101977/100000 : ℝ) * (-3271689250000/495154021 : ℝ) ≤ (210 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  (534659/100000 : ℝ) * (643466750000/495154021 : ℝ) + (101977/100000 : ℝ) * (-3271689250000/495154021 : ℝ) ≤ (210 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  (-1 : ℝ) * (-3271689250000/495154021 : ℝ) ≤ (22000 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  (1 : ℝ) * (-3271689250000/495154021 : ℝ) ≤ (22000 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (-722659/100000 : ℝ) * (643466750000/495154021 : ℝ) + (-156357/100000 : ℝ) * (-3271689250000/495154021 : ℝ) ≤ (940 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (722659/100000 : ℝ) * (643466750000/495154021 : ℝ) + (156357/100000 : ℝ) * (-3271689250000/495154021 : ℝ) ≤ (940 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  (6722399/2500000 : ℝ) * (643466750000/495154021 : ℝ) + (4839559/2500000 : ℝ) * (-3271689250000/495154021 : ℝ) ≤ (-4603157167323/495154021 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  ∀ z0 z1 : ℝ, (534659/100000 : ℝ) * z0 + (101977/100000 : ℝ) * z1 ≤ (210 : ℝ) →
  (-722659/100000 : ℝ) * z0 + (-156357/100000 : ℝ) * z1 ≤ (940 : ℝ) →
  (-6722399/2500000 : ℝ) * z0 + (-4839559/2500000 : ℝ) * z1 ≤ (4603157167323/495154021 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  intro z0 z1 h0 h1
  linear_combination (1223128363469/123788505250 : ℝ) * h0 + (950991846279/123788505250 : ℝ) * h1

def claim11 : Prop :=
  (0 : ℝ) ≤ (390 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  (0 : ℝ) ≤ (330 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (0 : ℝ) ≤ (61/10 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  (0 : ℝ) ≤ (91/10 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  (0 : ℝ) ≤ (210 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  (0 : ℝ) ≤ (36000 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  (0 : ℝ) ≤ (8000 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  (0 : ℝ) ≤ (630 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  (0 : ℝ) ≤ (1250 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  (-210 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  (-8000 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  (-36000 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  (-1250 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  (-630 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

def claim27 : Prop :=
  (-1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  norm_num

def claim28 : Prop :=
  (-1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (1 : ℝ) * z3 ≤ (1 : ℝ) →
  (1 : ℝ) * z3 ≤ (1 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  intro z0 z1 z2 z3 h0
  linear_combination (1 : ℝ) * h0

def claim30 : Prop :=
  (534659/100000 : ℝ) * (-1125856000/722659 : ℝ) + (101977/100000 : ℝ) * (8000 : ℝ) + (-210 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  (-534659/100000 : ℝ) * (-1125856000/722659 : ℝ) + (-101977/100000 : ℝ) * (8000 : ℝ) + (-210 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check31 : claim31 := by
  unfold claim31
  norm_num

def claim32 : Prop :=
  (1 : ℝ) * (8000 : ℝ) + (-8000 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  norm_num

def claim33 : Prop :=
  (-1 : ℝ) * (8000 : ℝ) + (-36000 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check33 : claim33 := by
  unfold claim33
  norm_num

def claim34 : Prop :=
  (722659/100000 : ℝ) * (-1125856000/722659 : ℝ) + (156357/100000 : ℝ) * (8000 : ℝ) + (-1250 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  norm_num

def claim35 : Prop :=
  (-722659/100000 : ℝ) * (-1125856000/722659 : ℝ) + (-156357/100000 : ℝ) * (8000 : ℝ) + (-630 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check35 : claim35 := by
  unfold claim35
  norm_num

def claim36 : Prop :=
  (-6722399/2500000 : ℝ) * (-1125856000/722659 : ℝ) + (-4839559/2500000 : ℝ) * (8000 : ℝ) ≤ (-5102588422626/451661875 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  norm_num

def claim37 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1 : ℝ) * z1 + (-8000 : ℝ) * z2 ≤ (0 : ℝ) →
  (722659/100000 : ℝ) * z0 + (156357/100000 : ℝ) * z1 + (-1250 : ℝ) * z2 ≤ (0 : ℝ) →
  (1 : ℝ) * z2 ≤ (1 : ℝ) →
  (6722399/2500000 : ℝ) * z0 + (4839559/2500000 : ℝ) * z1 ≤ (5102588422626/451661875 : ℝ)

private theorem check37 : claim37 := by
  unfold claim37
  intro z0 z1 z2 h0 h1 h2
  linear_combination (1223128363469/903323750000 : ℝ) * h0 + (6722399/18066475 : ℝ) * h1 + (5102588422626/451661875 : ℝ) * h2

def claim38 : Prop :=
  (534659/100000 : ℝ) * (485402400000/495154021 : ℝ) + (101977/100000 : ℝ) * (-2442967800000/495154021 : ℝ) + (-210 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check38 : claim38 := by
  unfold claim38
  norm_num

def claim39 : Prop :=
  (-534659/100000 : ℝ) * (485402400000/495154021 : ℝ) + (-101977/100000 : ℝ) * (-2442967800000/495154021 : ℝ) + (-210 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check39 : claim39 := by
  unfold claim39
  norm_num

def claim40 : Prop :=
  (1 : ℝ) * (-2442967800000/495154021 : ℝ) + (-8000 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check40 : claim40 := by
  unfold claim40
  norm_num

def claim41 : Prop :=
  (-1 : ℝ) * (-2442967800000/495154021 : ℝ) + (-36000 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check41 : claim41 := by
  unfold claim41
  norm_num

def claim42 : Prop :=
  (722659/100000 : ℝ) * (485402400000/495154021 : ℝ) + (156357/100000 : ℝ) * (-2442967800000/495154021 : ℝ) + (-1250 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check42 : claim42 := by
  unfold claim42
  norm_num

def claim43 : Prop :=
  (-722659/100000 : ℝ) * (485402400000/495154021 : ℝ) + (-156357/100000 : ℝ) * (-2442967800000/495154021 : ℝ) + (-630 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check43 : claim43 := by
  unfold claim43
  norm_num

def claim44 : Prop :=
  (6722399/2500000 : ℝ) * (485402400000/495154021 : ℝ) + (4839559/2500000 : ℝ) * (-2442967800000/495154021 : ℝ) ≤ (-85598181948426/12378850525 : ℝ)

private theorem check44 : claim44 := by
  unfold claim44
  norm_num

def claim45 : Prop :=
  ∀ z0 z1 z2 : ℝ, (534659/100000 : ℝ) * z0 + (101977/100000 : ℝ) * z1 + (-210 : ℝ) * z2 ≤ (0 : ℝ) →
  (-722659/100000 : ℝ) * z0 + (-156357/100000 : ℝ) * z1 + (-630 : ℝ) * z2 ≤ (0 : ℝ) →
  (1 : ℝ) * z2 ≤ (1 : ℝ) →
  (-6722399/2500000 : ℝ) * z0 + (-4839559/2500000 : ℝ) * z1 ≤ (85598181948426/12378850525 : ℝ)

private theorem check45 : claim45 := by
  unfold claim45
  intro z0 z1 z2 h0 h1 h2
  linear_combination (1223128363469/123788505250 : ℝ) * h0 + (950991846279/123788505250 : ℝ) * h1 + (85598181948426/12378850525 : ℝ) * h2

theorem constraints : (((((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) ∧ ((claim5 ∧ (claim6 ∧ claim7)) ∧ (claim8 ∧ (claim9 ∧ claim10)))) ∧ (((claim11 ∧ (claim12 ∧ claim13)) ∧ (claim14 ∧ (claim15 ∧ claim16))) ∧ ((claim17 ∧ (claim18 ∧ claim19)) ∧ (claim20 ∧ (claim21 ∧ claim22))))) ∧ ((((claim23 ∧ claim24) ∧ (claim25 ∧ (claim26 ∧ claim27))) ∧ ((claim28 ∧ (claim29 ∧ claim30)) ∧ (claim31 ∧ (claim32 ∧ claim33)))) ∧ (((claim34 ∧ (claim35 ∧ claim36)) ∧ (claim37 ∧ (claim38 ∧ claim39))) ∧ ((claim40 ∧ (claim41 ∧ claim42)) ∧ (claim43 ∧ (claim44 ∧ claim45)))))) :=
  ⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩, ⟨⟨check5, ⟨check6, check7⟩⟩, ⟨check8, ⟨check9, check10⟩⟩⟩⟩, ⟨⟨⟨check11, ⟨check12, check13⟩⟩, ⟨check14, ⟨check15, check16⟩⟩⟩, ⟨⟨check17, ⟨check18, check19⟩⟩, ⟨check20, ⟨check21, check22⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check23, check24⟩, ⟨check25, ⟨check26, check27⟩⟩⟩, ⟨⟨check28, ⟨check29, check30⟩⟩, ⟨check31, ⟨check32, check33⟩⟩⟩⟩, ⟨⟨⟨check34, ⟨check35, check36⟩⟩, ⟨check37, ⟨check38, check39⟩⟩⟩, ⟨⟨check40, ⟨check41, check42⟩⟩, ⟨check43, ⟨check44, check45⟩⟩⟩⟩⟩⟩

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
