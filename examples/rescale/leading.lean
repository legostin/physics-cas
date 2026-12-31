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
  (-2 : ℝ) * z0 + (-2 : ℝ) * z1 + (7 : ℝ) * z2 + (2 : ℝ) * z7 = (0 : ℝ)

def claim0 : Prop :=
  ∀ (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ), admissible z0 z1 z2 z3 z4 z5 z6 z7 → 0 ≤ (0:ℕ)

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 z3 z4 z5 z6 z7 h
  unfold admissible at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
  clear h0 h1 h2 h3 h4 h5
  omega

def claim1 : Prop :=
  ∃ (z0 z1 z2 z3 z4 z5 z6 z7 : ℝ), admissible z0 z1 z2 z3 z4 z5 z6 z7 ∧ (0:ℕ) = 0

private theorem check1 : claim1 := by
  unfold claim1
  refine ⟨(-8 : ℝ), (-2 : ℝ), (-2 : ℝ), (0 : ℝ), (0 : ℝ), (-3 : ℝ), (3 : ℝ), (-3 : ℝ), ?_⟩
  norm_num [admissible]

def claim2 : Prop :=
  ∀ (t0 t1 : ℝ),
  (-1 : ℝ)*((-8 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) + (-1 : ℝ)*((-2 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) + (5 : ℝ)*((-2 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) = (0 : ℝ) ∧
  (1 : ℝ)*((3 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) = (3 : ℝ) ∧
  (-2 : ℝ)*((-8 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) + (8 : ℝ)*((-2 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) = (0 : ℝ) ∧
  (-2 : ℝ)*((-8 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) + (5 : ℝ)*((-2 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) + (2 : ℝ)*((-3 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) = (0 : ℝ) ∧
  (-2 : ℝ)*((-2 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) + (5 : ℝ)*((-2 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) + (2 : ℝ)*((3 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) = (0 : ℝ) ∧
  (-2 : ℝ)*((-8 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) + (-2 : ℝ)*((-2 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) + (7 : ℝ)*((-2 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) + (2 : ℝ)*((-3 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) = (0 : ℝ) ∧
  (-1 : ℝ)*((-8 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) + (-1 : ℝ)*((-2 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) + (-16 : ℝ)*((-2 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) = (42 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1 ∧
  (-1 : ℝ)*((-8 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) + (-1 : ℝ)*((-2 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) + (-4 : ℝ)*((-2 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) = (18 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1 ∧
  (1 : ℝ)*((-8 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) + (1 : ℝ)*((-2 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) + (5 : ℝ)*((-2 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) = (-20 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1 ∧
  (1 : ℝ)*((-3 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) + (1 : ℝ)*((3 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) = (0 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1 ∧
  (1 : ℝ)*((3 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) + (1 : ℝ)*((-3 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1) = (0 : ℝ) + (0 : ℝ)*t0 + (0 : ℝ)*t1

private theorem check2 : claim2 := by
  unfold claim2
  intro t0 t1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem constraints : (claim0 ∧ (claim1 ∧ claim2)) :=
  ⟨check0, ⟨check1, check2⟩⟩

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
