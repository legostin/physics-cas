-- Algebra after compilation. Root isolation and differential geometry are external.
import PhysicsCAS.Extend

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 : ℝ, ((2 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((2 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((2 : ℝ)*((1/2 : ℝ) + (0 : ℝ))) = (1 : ℝ) ∧
    ((2 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((2 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((1 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((1 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((1 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((1 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((1 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((2 : ℝ)*((1/2 : ℝ) + (0 : ℝ))) = (1 : ℝ) ∧
    ((3 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((4 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((2 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((2 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((2 : ℝ)*((1/2 : ℝ) + (0 : ℝ))) = (1 : ℝ) ∧
    ((2 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((2 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((1 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((2 : ℝ)*((1/2 : ℝ) + (0 : ℝ))) = (1 : ℝ) ∧
    ((3 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((4 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((1 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((1 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((1 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ) ∧
    ((1 : ℝ)*((0 : ℝ) + (0 : ℝ))) = (0 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro z0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring

def claim1 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 : ℝ, ((2 : ℝ) * z0 = (0 : ℝ)) →
    ((2 : ℝ) * z2 = (0 : ℝ)) →
    ((2 : ℝ) * z5 = (1 : ℝ)) →
    ((2 : ℝ) * z9 = (0 : ℝ)) →
    ((2 : ℝ) * z14 = (0 : ℝ)) →
    ((1 : ℝ) * z1 = (0 : ℝ)) →
    ((1 : ℝ) * z4 = (0 : ℝ)) →
    ((1 : ℝ) * z8 = (0 : ℝ)) →
    ((1 : ℝ) * z13 = (0 : ℝ)) →
    ((2 : ℝ) * z3 = (1 : ℝ)) →
    ((2 : ℝ) * z6 = (0 : ℝ)) →
    ((2 : ℝ) * z10 = (0 : ℝ)) →
    ((1 : ℝ) * z7 = (0 : ℝ)) →
    ((1 : ℝ) * z11 = (0 : ℝ)) →
    z0 = (0 : ℝ) + ((0 : ℝ)) ∧
    z1 = (0 : ℝ) + ((0 : ℝ)) ∧
    z2 = (0 : ℝ) + ((0 : ℝ)) ∧
    z3 = (1/2 : ℝ) + ((0 : ℝ)) ∧
    z4 = (0 : ℝ) + ((0 : ℝ)) ∧
    z5 = (1/2 : ℝ) + ((0 : ℝ)) ∧
    z6 = (0 : ℝ) + ((0 : ℝ)) ∧
    z7 = (0 : ℝ) + ((0 : ℝ)) ∧
    z8 = (0 : ℝ) + ((0 : ℝ)) ∧
    z9 = (0 : ℝ) + ((0 : ℝ)) ∧
    z10 = (0 : ℝ) + ((0 : ℝ)) ∧
    z11 = (0 : ℝ) + ((0 : ℝ)) ∧
    z13 = (0 : ℝ) + ((0 : ℝ)) ∧
    z14 = (0 : ℝ) + ((0 : ℝ))

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (1/2 : ℝ) * h0
  · linear_combination (1 : ℝ) * h5
  · linear_combination (1/2 : ℝ) * h1
  · linear_combination (1/2 : ℝ) * h9
  · linear_combination (1 : ℝ) * h6
  · linear_combination (1/2 : ℝ) * h2
  · linear_combination (1/2 : ℝ) * h10
  · linear_combination (1 : ℝ) * h12
  · linear_combination (1 : ℝ) * h7
  · linear_combination (1/2 : ℝ) * h3
  · linear_combination (1/2 : ℝ) * h11
  · linear_combination (1 : ℝ) * h13
  · linear_combination (1 : ℝ) * h8
  · linear_combination (1/2 : ℝ) * h4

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
