-- Algebra after compilation. Root isolation and differential geometry are external.
import PhysicsCAS.Extend

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 : ℝ, ((1 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((1 : ℝ)*((0 : ℝ) + (0 : ℝ)) + (1 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((1 : ℝ)*((0 : ℝ) + (1 : ℝ) * z0) + (1 : ℝ)*((1 : ℝ) + (-2 : ℝ) * z0) + (1 : ℝ)*((0 : ℝ) + (1 : ℝ) * z0)) = (1 : ℝ) ∧
    ((1 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((2 : ℝ)*((0 : ℝ) + (1 : ℝ) * z0) + (1 : ℝ)*((1 : ℝ) + (-2 : ℝ) * z0)) = (1 : ℝ) ∧
    ((1 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((1 : ℝ)*((1 : ℝ) + (-2 : ℝ) * z0) + (2 : ℝ)*((0 : ℝ) + (1 : ℝ) * z0)) = (1 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro z0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring

def claim1 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, ((1 : ℝ) * z0 = (0 : ℝ)) →
    ((1 : ℝ) * z1 + (1 : ℝ) * z2 = (0 : ℝ)) →
    ((1 : ℝ) * z3 + (1 : ℝ) * z4 + (1 : ℝ) * z5 = (1 : ℝ)) →
    ((1 : ℝ) * z1 = (0 : ℝ)) →
    ((2 : ℝ) * z3 + (1 : ℝ) * z4 = (1 : ℝ)) →
    z0 = (0 : ℝ) + ((0 : ℝ)) ∧
    z1 = (0 : ℝ) + ((0 : ℝ)) ∧
    z2 = (0 : ℝ) + ((0 : ℝ)) ∧
    z3 = (0 : ℝ) + ((1 : ℝ) * z5) ∧
    z4 = (1 : ℝ) + ((-2 : ℝ) * z5)

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (1 : ℝ) * h0
  · linear_combination (1 : ℝ) * h3
  · linear_combination (1 : ℝ) * h1 + (-1 : ℝ) * h3
  · linear_combination (-1 : ℝ) * h2 + (1 : ℝ) * h4
  · linear_combination (2 : ℝ) * h2 + (-1 : ℝ) * h4

def claim2 : Prop :=
  ∀ z0 : ℝ, ((2 : ℝ) * z0 = (0 : ℝ)) →
    z0 = (0 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 h0
  linear_combination (1/2 : ℝ) * h0

theorem constraints : claim0 ∧ claim1 ∧ claim2 :=
  ⟨check0, check1, check2⟩

end Generated
#print axioms Generated.constraints
#print axioms Extend.invisible
#print axioms Extend.margin
#print axioms Extend.tangent
#print axioms Extend.charges
#print axioms Extend.evenObstruction
#print axioms Extend.interval
#print axioms Extend.horizon
#print axioms Extend.gap
#print axioms Extend.fast
#print axioms Extend.angular
