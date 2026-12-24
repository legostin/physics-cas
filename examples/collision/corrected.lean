-- Compiled delay scales, offsets and rows. PDE reduction is external.
import PhysicsCAS.Collision

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  0 < (262144/969969 : ℝ) ∧ (262144/969969 : ℝ) = (262144/969969 : ℝ) * ((1 : ℝ) + (0 : ℝ))

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  0 < (34394098106368/93214044180225 : ℝ) ∧ (137576392425472/93214044180225 : ℝ) = (34394098106368/93214044180225 : ℝ) * ((2 : ℝ) + (2 : ℝ))

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  (1 : ℝ) * (1 : ℝ) = (1 : ℝ) ∧
    (1 : ℝ) * (2 : ℝ) = (2 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  ∀ z0 z1 : ℝ, ((1 : ℝ) * z0 = (1 : ℝ)) →
    ((1 : ℝ) * z1 = (2 : ℝ)) →
    z0 = (1 : ℝ) ∧ z1 = (2 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro z0 z1 h0 h1
  refine ⟨?_, ?_⟩
  · linear_combination (1 : ℝ) * h0
  · linear_combination (1 : ℝ) * h1

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 :=
  ⟨check0, check1, check2, check3⟩

end Generated
#print axioms Generated.constraints
#print axioms Collision.split
#print axioms Collision.flux
#print axioms Collision.moment
#print axioms Collision.cascade
#print axioms Collision.separate
#print axioms Collision.recover
#print axioms Collision.sixth
#print axioms Collision.below
#print axioms Collision.above
