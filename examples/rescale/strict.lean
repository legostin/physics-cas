-- Optimal cost over the reals or rational finite-trial arithmetic.
-- Model assembly, full enumeration and interval evaluation are external.
import PhysicsCAS.Rescale

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 48000000
set_option maxRecDepth 24000

def admissible (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ) : Prop :=
  (-1 : ℝ) * z0 + (-1 : ℝ) * z1 + (5 : ℝ) * z2 = (0 : ℝ) ∧
  (1 : ℝ) * z6 = (3 : ℝ) ∧
  (-2 : ℝ) * z0 + (8 : ℝ) * z2 = (0 : ℝ) ∧
  (-2 : ℝ) * z0 + (5 : ℝ) * z2 + (2 : ℝ) * z5 = (0 : ℝ) ∧
  (-2 : ℝ) * z1 + (5 : ℝ) * z2 + (2 : ℝ) * z6 = (0 : ℝ) ∧
  (-2 : ℝ) * z0 + (-2 : ℝ) * z1 + (7 : ℝ) * z2 + (2 : ℝ) * z7 = (0 : ℝ) ∧
  (3 : ℝ) * z2 = (0 : ℝ) ∧
  (3 : ℝ) * z2 + (2 : ℝ) * z3 = (0 : ℝ) ∧
  (3 : ℝ) * z2 + (2 : ℝ) * z4 = (0 : ℝ) ∧
  (-1 : ℝ) * z0 + (4 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z5 = (0 : ℝ) ∧
  (-1 : ℝ) * z1 + (4 : ℝ) * z2 + (1 : ℝ) * z4 + (1 : ℝ) * z6 = (0 : ℝ) ∧
  (-1 : ℝ) * z0 + (-1 : ℝ) * z1 + (5 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4 + (1 : ℝ) * z7 = (0 : ℝ) ∧
  (3 : ℝ) * z2 + (2 : ℝ) * z3 + (2 : ℝ) * z4 = (0 : ℝ)

def claim0 : Prop :=
  ∀ (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ), admissible z0 z1 z2 z3 z4 z5 z6 z7 → False

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 z3 z4 z5 z6 z7 h
  unfold admissible at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  have contra : (0:ℝ) = 1 := by
    linear_combination (1/3 : ℝ) * h0 + (1/3 : ℝ) * h1 + (-1/6 : ℝ) * h2 + (-1/6 : ℝ) * h4 + (1/6 : ℝ) * h6
  exact zero_ne_one contra

theorem constraints : claim0 :=
  check0

end Generated
#print axioms Generated.constraints
#print axioms FluxBalance.agree
#print axioms FluxBalance.recover
#print axioms FluxBalance.valid
#print axioms FluxBalance.fixed
#print axioms FluxBalance.balanced
#print axioms FluxBalance.budget
#print axioms FluxBalance.costs
#print axioms FluxBalance.second
#print axioms FluxBalance.wall
#print axioms FluxBalance.mixed
#print axioms FluxBalance.split
#print axioms FluxBalance.defect
#print axioms FluxBalance.bound
#print axioms FluxBalance.strict
#print axioms FluxBalance.zero
#print axioms FluxBalance.radialCost
#print axioms FluxBalance.pressure
#print axioms FluxBalance.signs
#print axioms FluxPath.envelope
#print axioms FluxPath.physical
#print axioms FluxPath.partialSlope
#print axioms FluxPath.response
#print axioms FluxPath.inverse
#print axioms FluxPath.growth
#print axioms FluxPath.falling
#print axioms FluxPath.noReturn
#print axioms FluxPath.rising
#print axioms FluxPath.retune
#print axioms FluxSharp.sufficient
#print axioms FluxSharp.exampleState
#print axioms FluxSharp.unique
#print axioms FluxTrial.commute
#print axioms FluxTrial.volume
#print axioms FluxTrial.gauge
#print axioms FluxTrial.scale
#print axioms FluxTrial.exactTrial
#print axioms FluxTrial.factor
#print axioms Rescale.coefficient
#print axioms Rescale.positive
#print axioms Rescale.finite
#print axioms Rescale.drop
#print axioms Rescale.negative
#print axioms Rescale.robust
#print axioms Rescale.boundary
#print axioms MonotoneBranch.compare
#print axioms MonotoneBranch.scaleSlope
#print axioms MonotoneBranch.scaled
#print axioms Minimum.growth
#print axioms Minimum.interval
#print axioms Minimum.isolate
#print axioms Minimum.transverse
#print axioms GramFloor.sum_eq
#print axioms GramFloor.gram
#print axioms GramFloor.small
#print axioms GramFloor.floor
#print axioms GramFloor.integer
#print axioms FluxClass.realizes
#print axioms FluxClass.inverse
#print axioms FluxClass.full
