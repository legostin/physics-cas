-- Verified over each compiled cell and the whole signal segment. Assembly of
-- the physical rows, substitutions at the best upper point and the cell partition are external.
import PhysicsCAS.Reciprocity

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (0 : ℝ) ≤ (0 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  (-1 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

noncomputable def fit0 : ℝ := (-2 : ℝ)

noncomputable def fit1 : ℝ := (-2 : ℝ)

noncomputable def fit2 : ℝ := (-2 : ℝ)

def claim2 : Prop :=
  ((1 : ℝ) * fit0) = (-2 : ℝ) ∧
    ((1 : ℝ) * fit1) = (-2 : ℝ) ∧
    ((1 : ℝ) * fit1) = (-2 : ℝ) ∧
    ((1 : ℝ) * fit2) = (-2 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num [fit0,fit1,fit2]

def claim3 : Prop :=
  ∀ x u k z0 z1 z2 : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ u → u ≤ 1 →
    ((-2 : ℝ)) ≤ (((1 : ℝ)) * z1 + (1 : ℝ) * k) →
    ((4 : ℝ)) ≤ (((-1 : ℝ)) * z1 + (1 : ℝ) * k) →
    (1 : ℝ) ≤ k

private theorem check3 : claim3 := by
  unfold claim3
  intro x u k z0 z1 z2 hx hx' hu hu' h0 h1
  have bx : 0 ≤ 1-x := sub_nonneg.mpr hx'
  have bu : 0 ≤ 1-u := sub_nonneg.mpr hu'
  have mass : 0 < ((1 : ℝ)) := by positivity
  have slack : 0 ≤ ((0 : ℝ)) := by positivity
  apply ReciprocityLaw.contrast mass
  linear_combination ((1/2 : ℝ)) * h0 +
    ((1/2 : ℝ)) * h1 +
    slack

def claim4 : Prop :=
  (0 : ℝ) ≤ (1 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

theorem constraints : ((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) :=
  ⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms ReciprocityLaw.compile
#print axioms ReciprocityLaw.symmetric
#print axioms ReciprocityLaw.transfer
#print axioms ReciprocityLaw.reciprocal
#print axioms ReciprocityLaw.four
#print axioms ReciprocityLaw.selected
#print axioms ReciprocityLaw.directions
#print axioms ReciprocityLaw.sidebands
#print axioms ReciprocityLaw.realize
#print axioms ReciprocityLaw.contrast
#print axioms ReciprocityLaw.improve
