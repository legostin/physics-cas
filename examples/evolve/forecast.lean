-- Rational checks on the supplied matrix, moments, boxes and margins.
-- Model compilation, coverage, extrema and calendar search are external.
import PhysicsCAS.Evolve

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxRecDepth 10000

def claim0 : Prop :=
  0 < (32 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  ((123467/2:ℚ)-(123403/2:ℚ) = (32:ℚ)) ∧
  ((123531/2:ℚ)-(123467/2:ℚ) = (32:ℚ)) ∧
  (0 < (22841774457/10000000000:ℚ)) ∧
  (4*(22841774457/40000000000:ℚ) = (22841774457/10000000000:ℚ)) ∧
  ((22841774457/10000000000:ℚ) ≤ max ((0:ℚ)-(-35273935283/5000000000:ℚ)) ((-28406507031/4000000000:ℚ)-(0:ℚ))) ∧
  ((22841774457/10000000000:ℚ) ≤ max ((0:ℚ)-(-47584208339/10000000000:ℚ)) ((-47706096109/10000000000:ℚ)-(0:ℚ))) ∧
  ((22841774457/10000000000:ℚ) ≤ max ((-28406507031/4000000000:ℚ)-(-47584208339/10000000000:ℚ)) ((-47706096109/10000000000:ℚ)-(-35273935283/5000000000:ℚ))) ∧
  ((0:ℚ) ≤ (0:ℚ)) ∧
  ((-28406507031/4000000000:ℚ) ≤ (-35273935283/5000000000:ℚ)) ∧
  ((-28406507031/4000000000:ℚ) ≤ (-141450614223/20000000000:ℚ) ∧ (-35273935283/5000000000:ℚ) ≤ (-35273935283/5000000000:ℚ)) ∧
  ((-28406507031/4000000000:ℚ) ≤ (-28406507031/4000000000:ℚ) ∧ (-70798837847/10000000000:ℚ) ≤ (-35273935283/5000000000:ℚ)) ∧
  ((-47706096109/10000000000:ℚ) ≤ (-47584208339/10000000000:ℚ)) ∧
  ((-47706096109/10000000000:ℚ) ≤ (-47706096109/10000000000:ℚ) ∧ (-47584208339/10000000000:ℚ) ≤ (-47584208339/10000000000:ℚ))

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

theorem constraints : (claim0 ∧ claim1) :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms EvolveLaw.decrease
#print axioms EvolveLaw.regular
#print axioms EvolveLaw.energy
#print axioms EvolveLaw.displacement
#print axioms EvolveLaw.tube
#print axioms EvolveLaw.residual
#print axioms EvolveLaw.potential
#print axioms EvolveLaw.readout
#print axioms EvolveLaw.moment
#print axioms EvolveLaw.charges
#print axioms EvolveLaw.contrast
#print axioms EvolveLaw.separation
#print axioms EvolveLaw.gradient
#print axioms EvolveLaw.pair
#print axioms EvolveLaw.centroid
