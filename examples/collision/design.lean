-- Compiled delay scales, offsets and rows. PDE reduction is external.
import PhysicsCAS.Collision

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, ((1/262144 : ℝ) * z0 + (1/1073741824 : ℝ) * z3 = (0 : ℝ)) →
    ((1/262144 : ℝ) * z0 + (1/262144 : ℝ) * z1 + (1/262144 : ℝ) * z2 + (1/536870912 : ℝ) * z3 = (0 : ℝ)) →
    ((1/262144 : ℝ) * z2 + (1/1073741824 : ℝ) * z3 = (0 : ℝ)) →
    ((1/262144 : ℝ) * z2 + (1/268435456 : ℝ) * z3 = (0 : ℝ)) →
    z0 = (0 : ℝ) ∧ z1 = (0 : ℝ) ∧ z2 = (0 : ℝ) ∧ z3 = (0 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 z3 h0 h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (262144 : ℝ) * h0 + (262144/3 : ℝ) * h2 + (-262144/3 : ℝ) * h3
  · linear_combination (-262144 : ℝ) * h0 + (262144 : ℝ) * h1 + (-262144 : ℝ) * h2
  · linear_combination (1048576/3 : ℝ) * h2 + (-262144/3 : ℝ) * h3
  · linear_combination (-1073741824/3 : ℝ) * h2 + (1073741824/3 : ℝ) * h3

def claim1 : Prop :=
  (262144 : ℝ) * (1/262144 : ℝ) = (1 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (262144/3 : ℝ) * (1/262144 : ℝ) + (-262144/3 : ℝ) * (1/262144 : ℝ) = (0 : ℝ) ∧
    (262144 : ℝ) * (1/1073741824 : ℝ) + (262144/3 : ℝ) * (1/1073741824 : ℝ) + (-262144/3 : ℝ) * (1/268435456 : ℝ) = (0 : ℝ) ∧
    (-262144 : ℝ) * (1/262144 : ℝ) + (262144 : ℝ) * (1/262144 : ℝ) = (0 : ℝ) ∧
    (262144 : ℝ) * (1/262144 : ℝ) = (1 : ℝ) ∧
    (262144 : ℝ) * (1/262144 : ℝ) + (-262144 : ℝ) * (1/262144 : ℝ) = (0 : ℝ) ∧
    (-262144 : ℝ) * (1/1073741824 : ℝ) + (262144 : ℝ) * (1/536870912 : ℝ) + (-262144 : ℝ) * (1/1073741824 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (1048576/3 : ℝ) * (1/262144 : ℝ) + (-262144/3 : ℝ) * (1/262144 : ℝ) = (1 : ℝ) ∧
    (1048576/3 : ℝ) * (1/1073741824 : ℝ) + (-262144/3 : ℝ) * (1/268435456 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (0 : ℝ) = (0 : ℝ) ∧
    (-1073741824/3 : ℝ) * (1/262144 : ℝ) + (1073741824/3 : ℝ) * (1/262144 : ℝ) = (0 : ℝ) ∧
    (-1073741824/3 : ℝ) * (1/1073741824 : ℝ) + (1073741824/3 : ℝ) * (1/268435456 : ℝ) = (1 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

theorem constraints : claim0 ∧ claim1 :=
  ⟨check0, check1⟩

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
