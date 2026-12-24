-- Compiled delay scales, offsets and rows. PDE reduction is external.
import PhysicsCAS.Collision

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  0 < (16777216/969969 : ℝ) ∧ (683/10346336 : ℝ) = (16777216/969969 : ℝ) * ((2049/536870912 : ℝ) + (0 : ℝ))

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  0 < (33554432/2909907 : ℝ) ∧ (683/7759752 : ℝ) = (33554432/2909907 : ℝ) * ((2049/268435456 : ℝ) + (0 : ℝ))

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  0 < (16777216/969969 : ℝ) ∧ (683/10346336 : ℝ) = (16777216/969969 : ℝ) * ((2049/536870912 : ℝ) + (0 : ℝ))

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  0 < (16777216/969969 : ℝ) ∧ (9/136136 : ℝ) = (16777216/969969 : ℝ) * ((513/134217728 : ℝ) + (0 : ℝ))

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  (1/262144 : ℝ) * (1 : ℝ) + (1/1073741824 : ℝ) * (2 : ℝ) = (2049/536870912 : ℝ) ∧
    (1/262144 : ℝ) * (1 : ℝ) + (1/262144 : ℝ) * (1 : ℝ) + (1/536870912 : ℝ) * (2 : ℝ) = (2049/268435456 : ℝ) ∧
    (1/262144 : ℝ) * (1 : ℝ) + (1/1073741824 : ℝ) * (2 : ℝ) = (2049/536870912 : ℝ) ∧
    (1/262144 : ℝ) * (1 : ℝ) + (1/268435456 : ℝ) * (2 : ℝ) = (513/134217728 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, ((1/262144 : ℝ) * z0 + (1/1073741824 : ℝ) * z3 = (2049/536870912 : ℝ)) →
    ((1/262144 : ℝ) * z0 + (1/262144 : ℝ) * z1 + (1/262144 : ℝ) * z2 + (1/536870912 : ℝ) * z3 = (2049/268435456 : ℝ)) →
    ((1/262144 : ℝ) * z2 + (1/1073741824 : ℝ) * z3 = (2049/536870912 : ℝ)) →
    ((1/262144 : ℝ) * z2 + (1/268435456 : ℝ) * z3 = (513/134217728 : ℝ)) →
    z0 = (1 : ℝ) ∧ z1 = (0 : ℝ) ∧ z2 = (1 : ℝ) ∧ z3 = (2 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  intro z0 z1 z2 z3 h0 h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (262144 : ℝ) * h0 + (262144/3 : ℝ) * h2 + (-262144/3 : ℝ) * h3
  · linear_combination (-262144 : ℝ) * h0 + (262144 : ℝ) * h1 + (-262144 : ℝ) * h2
  · linear_combination (1048576/3 : ℝ) * h2 + (-262144/3 : ℝ) * h3
  · linear_combination (-1073741824/3 : ℝ) * h2 + (1073741824/3 : ℝ) * h3

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 ∧ claim4 ∧ claim5 :=
  ⟨check0, check1, check2, check3, check4, check5⟩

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
