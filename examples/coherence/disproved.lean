-- Identities for arbitrary source strengths, ambiguity witnesses and compiled LP facts.
-- Matrix construction, generic ranks, plan search and projection assembly are external.
import PhysicsCAS.Coherence

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ x0 x1 x2 g0 g1 g2 : ℝ, (1 : ℝ) * (g0 * ((1 : ℝ) * x0)) * (g1 * ((1 : ℝ) * x1)) * (g2 * ((1 : ℝ) * x2)) + (-1 : ℝ) * (g0 * ((1 : ℝ) * x1)) * (g1 * ((1 : ℝ) * x2)) * (g2 * ((1 : ℝ) * x0)) = 0

private theorem check0 : claim0 := by
  unfold claim0
  intro x0 x1 x2 g0 g1 g2
  ring

def claim1 : Prop :=
  (0 : ℝ) ≤ (0 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  (-1 : ℝ) * (5 : ℝ) + (1 : ℝ) * (5 : ℝ) ≤ (0 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  (1 : ℝ) * (5 : ℝ) + (-1 : ℝ) * (5 : ℝ) ≤ (0 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  (-1 : ℝ) * (10 : ℝ) + (2 : ℝ) * (5 : ℝ) ≤ (0 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  (1 : ℝ) * (10 : ℝ) + (-2 : ℝ) * (5 : ℝ) ≤ (0 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (-1 : ℝ) * (10 : ℝ) + (3 : ℝ) * (10/3 : ℝ) ≤ (0 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (1 : ℝ) * (10 : ℝ) + (-3 : ℝ) * (10/3 : ℝ) ≤ (0 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  (-1 : ℝ) * (40/3 : ℝ) + (4 : ℝ) * (10/3 : ℝ) ≤ (0 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (1 : ℝ) * (40/3 : ℝ) + (-4 : ℝ) * (10/3 : ℝ) ≤ (0 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  (-1 : ℝ) * (5 : ℝ) + (5 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  (1 : ℝ) * (5 : ℝ) + (-5 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (-1 : ℝ) * (5 : ℝ) ≤ (-1 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  (-1 : ℝ) * (10/3 : ℝ) ≤ (-1 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  True

private theorem check15 : claim15 := by
  unfold claim15
  trivial

def claim16 : Prop :=
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  (1 : ℝ) * (2 : ℝ) ≤ (2 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  (-1 : ℝ) * (2 : ℝ) ≤ (-2 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  (1 : ℝ) * (3 : ℝ) ≤ (3 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  (-1 : ℝ) * (3 : ℝ) ≤ (-3 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  (1 : ℝ) * (4 : ℝ) ≤ (4 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  (-1 : ℝ) * (4 : ℝ) ≤ (-4 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  (1 : ℝ) * (5 : ℝ) ≤ (5 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  (-1 : ℝ) * (5 : ℝ) ≤ (-5 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  (-1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  (-1 : ℝ) * (5 : ℝ) ≤ (0 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

def claim27 : Prop :=
  (-1 : ℝ) * (10/3 : ℝ) ≤ (0 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  norm_num

def claim28 : Prop :=
  (-1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  (-1 : ℝ) * (5 : ℝ) + (1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  norm_num

def claim30 : Prop :=
  (-1 : ℝ) * (10/3 : ℝ) + (1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 : ℝ, (1 : ℝ) * z6 ≤ (1 : ℝ) →
  (1 : ℝ) * z6 ≤ (1 : ℝ)

private theorem check31 : claim31 := by
  unfold claim31
  intro z0 z1 z2 z3 z4 z5 z6 h0
  linear_combination (1 : ℝ) * h0

def claim32 : Prop :=
  (1 : ℝ) * (40/3 : ℝ) ≤ (40/3 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  norm_num

def claim33 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1 : ℝ) * z0 + (5 : ℝ) * z3 ≤ (0 : ℝ) →
  (1 : ℝ) * z0 + (-1 : ℝ) * z4 ≤ (0 : ℝ) →
  (-1 : ℝ) * z1 + (2 : ℝ) * z4 ≤ (0 : ℝ) →
  (1 : ℝ) * z1 + (-3 : ℝ) * z5 ≤ (0 : ℝ) →
  (-1 : ℝ) * z2 + (4 : ℝ) * z5 ≤ (0 : ℝ) →
  (-1 : ℝ) * z3 ≤ (-1 : ℝ) →
  (-1 : ℝ) * z2 ≤ (-40/3 : ℝ)

private theorem check33 : claim33 := by
  unfold claim33
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2 h3 h4 h5
  linear_combination (8/3 : ℝ) * h0 + (8/3 : ℝ) * h1 + (4/3 : ℝ) * h2 + (4/3 : ℝ) * h3 + (1 : ℝ) * h4 + (40/3 : ℝ) * h5

def claim34 : Prop :=
  (-1 : ℝ) * (40/3 : ℝ) ≤ (-40/3 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  norm_num

def claim35 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1 : ℝ) * z0 + (-5 : ℝ) * z3 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (1 : ℝ) * z4 ≤ (0 : ℝ) →
  (1 : ℝ) * z1 + (-2 : ℝ) * z4 ≤ (0 : ℝ) →
  (-1 : ℝ) * z1 + (3 : ℝ) * z5 ≤ (0 : ℝ) →
  (1 : ℝ) * z2 + (-4 : ℝ) * z5 ≤ (0 : ℝ) →
  (1 : ℝ) * z3 ≤ (1 : ℝ) →
  (1 : ℝ) * z2 ≤ (40/3 : ℝ)

private theorem check35 : claim35 := by
  unfold claim35
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2 h3 h4 h5
  linear_combination (8/3 : ℝ) * h0 + (8/3 : ℝ) * h1 + (4/3 : ℝ) * h2 + (4/3 : ℝ) * h3 + (1 : ℝ) * h4 + (40/3 : ℝ) * h5

def claim36 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 : ℝ, (-1 : ℝ) * z0 + (5 : ℝ) * z3 ≤ (0 : ℝ) →
  (1 : ℝ) * z0 + (-1 : ℝ) * z4 ≤ (0 : ℝ) →
  (-1 : ℝ) * z1 + (2 : ℝ) * z4 ≤ (0 : ℝ) →
  (1 : ℝ) * z1 + (3 : ℝ) * z5 ≤ (0 : ℝ) →
  (-1 : ℝ) * z3 ≤ (-1 : ℝ) →
  (-1 : ℝ) * z5 ≤ (0 : ℝ) →
  (0 : ℝ) ≤ (-10/19 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  intro z0 z1 z2 z3 z4 z5 z6 h0 h1 h2 h3 h4 h5
  linear_combination (2/19 : ℝ) * h0 + (2/19 : ℝ) * h1 + (1/19 : ℝ) * h2 + (1/19 : ℝ) * h3 + (10/19 : ℝ) * h4 + (3/19 : ℝ) * h5

def claim37 : Prop :=
  (-10/19 : ℝ) < 0

private theorem check37 : claim37 := by
  unfold claim37
  norm_num

def claim38 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 : ℝ, (-1 : ℝ) * z0 + (5 : ℝ) * z3 ≤ (0 : ℝ) →
  (1 : ℝ) * z0 + (1 : ℝ) * z4 ≤ (0 : ℝ) →
  (-1 : ℝ) * z3 ≤ (-1 : ℝ) →
  (-1 : ℝ) * z4 ≤ (0 : ℝ) →
  (0 : ℝ) ≤ (-5/8 : ℝ)

private theorem check38 : claim38 := by
  unfold claim38
  intro z0 z1 z2 z3 z4 z5 z6 h0 h1 h2 h3
  linear_combination (1/8 : ℝ) * h0 + (1/8 : ℝ) * h1 + (5/8 : ℝ) * h2 + (1/8 : ℝ) * h3

def claim39 : Prop :=
  (-5/8 : ℝ) < 0

private theorem check39 : claim39 := by
  unfold claim39
  norm_num

def claim40 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1 : ℝ) * z0 + (1 : ℝ) * z3 ≤ (0 : ℝ) →
  (1 : ℝ) * z1 + (-2 : ℝ) * z3 ≤ (0 : ℝ) →
  (-1 : ℝ) * z1 + (3 : ℝ) * z4 ≤ (0 : ℝ) →
  (1 : ℝ) * z2 + (-4 : ℝ) * z4 ≤ (0 : ℝ) →
  (1 : ℝ) * z0 + (-5 : ℝ) * z5 ≤ (0 : ℝ) →
  (-1 : ℝ) * z2 + (14 : ℝ) * z5 ≤ (0 : ℝ) →
  (-1 : ℝ) * z5 ≤ (-1 : ℝ) →
  (0 : ℝ) ≤ (-1/16 : ℝ)

private theorem check40 : claim40 := by
  unfold claim40
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2 h3 h4 h5 h6
  linear_combination (1/4 : ℝ) * h0 + (1/8 : ℝ) * h1 + (1/8 : ℝ) * h2 + (3/32 : ℝ) * h3 + (1/4 : ℝ) * h4 + (3/32 : ℝ) * h5 + (1/16 : ℝ) * h6

def claim41 : Prop :=
  (-1/16 : ℝ) < 0

private theorem check41 : claim41 := by
  unfold claim41
  norm_num

def claim42 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1 : ℝ) * z2 + (4 : ℝ) * z4 ≤ (0 : ℝ) →
  (1 : ℝ) * z2 + (14 : ℝ) * z5 ≤ (0 : ℝ) →
  (-1 : ℝ) * z4 ≤ (-1 : ℝ) →
  (-1 : ℝ) * z5 ≤ (-1 : ℝ) →
  (0 : ℝ) ≤ (-9/10 : ℝ)

private theorem check42 : claim42 := by
  unfold claim42
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2 h3
  linear_combination (1/20 : ℝ) * h0 + (1/20 : ℝ) * h1 + (1/5 : ℝ) * h2 + (7/10 : ℝ) * h3

def claim43 : Prop :=
  (-9/10 : ℝ) < 0

private theorem check43 : claim43 := by
  unfold claim43
  norm_num

def claim44 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1 : ℝ) * z2 + (4 : ℝ) * z4 ≤ (0 : ℝ) →
  (-1 : ℝ) * z2 + (14 : ℝ) * z5 ≤ (0 : ℝ) →
  (-1 : ℝ) * z4 ≤ (-1 : ℝ) →
  (-1 : ℝ) * z5 ≤ (-1 : ℝ) →
  (0 : ℝ) ≤ (-9/10 : ℝ)

private theorem check44 : claim44 := by
  unfold claim44
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2 h3
  linear_combination (1/20 : ℝ) * h0 + (1/20 : ℝ) * h1 + (1/5 : ℝ) * h2 + (7/10 : ℝ) * h3

def claim45 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (-1 : ℝ) * z1 + (2 : ℝ) * z3 ≤ (0 : ℝ) →
  (1 : ℝ) * z1 + (3 : ℝ) * z4 ≤ (0 : ℝ) →
  (-1 : ℝ) * z2 + (-4 : ℝ) * z4 ≤ (0 : ℝ) →
  (1 : ℝ) * z2 + (14 : ℝ) * z5 ≤ (0 : ℝ) →
  (-1 : ℝ) * z3 ≤ (-1 : ℝ) →
  (-1 : ℝ) * z5 ≤ (-1 : ℝ) →
  (0 : ℝ) ≤ (-25/32 : ℝ)

private theorem check45 : claim45 := by
  unfold claim45
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2 h3 h4 h5
  linear_combination (1/16 : ℝ) * h0 + (1/16 : ℝ) * h1 + (3/64 : ℝ) * h2 + (3/64 : ℝ) * h3 + (1/8 : ℝ) * h4 + (21/32 : ℝ) * h5

def claim46 : Prop :=
  (-25/32 : ℝ) < 0

private theorem check46 : claim46 := by
  unfold claim46
  norm_num

theorem constraints : (((((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) ∧ ((claim5 ∧ (claim6 ∧ claim7)) ∧ (claim8 ∧ (claim9 ∧ claim10)))) ∧ (((claim11 ∧ (claim12 ∧ claim13)) ∧ (claim14 ∧ (claim15 ∧ claim16))) ∧ ((claim17 ∧ (claim18 ∧ claim19)) ∧ (claim20 ∧ (claim21 ∧ claim22))))) ∧ ((((claim23 ∧ (claim24 ∧ claim25)) ∧ (claim26 ∧ (claim27 ∧ claim28))) ∧ ((claim29 ∧ (claim30 ∧ claim31)) ∧ (claim32 ∧ (claim33 ∧ claim34)))) ∧ (((claim35 ∧ (claim36 ∧ claim37)) ∧ (claim38 ∧ (claim39 ∧ claim40))) ∧ ((claim41 ∧ (claim42 ∧ claim43)) ∧ (claim44 ∧ (claim45 ∧ claim46)))))) :=
  ⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩, ⟨⟨check5, ⟨check6, check7⟩⟩, ⟨check8, ⟨check9, check10⟩⟩⟩⟩, ⟨⟨⟨check11, ⟨check12, check13⟩⟩, ⟨check14, ⟨check15, check16⟩⟩⟩, ⟨⟨check17, ⟨check18, check19⟩⟩, ⟨check20, ⟨check21, check22⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check23, ⟨check24, check25⟩⟩, ⟨check26, ⟨check27, check28⟩⟩⟩, ⟨⟨check29, ⟨check30, check31⟩⟩, ⟨check32, ⟨check33, check34⟩⟩⟩⟩, ⟨⟨⟨check35, ⟨check36, check37⟩⟩, ⟨check38, ⟨check39, check40⟩⟩⟩, ⟨⟨check41, ⟨check42, check43⟩⟩, ⟨check44, ⟨check45, check46⟩⟩⟩⟩⟩⟩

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
