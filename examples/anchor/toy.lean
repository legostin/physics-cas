-- Drift cancellation, signed-filter transfer and energy thresholds use compiled bounds.
-- Geometry assembly, Bernstein controls, instrument kernels and raw data reduction are external.
import PhysicsCAS.Anchor

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (1 : ℝ) ≤ (1 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  ∀ (f : ℝ → ℝ), AnchorLaw.Cut f (0 : ℝ) (2 : ℝ) 1 (2 : ℝ) (1 : ℝ) (1 : ℝ) →
    AnchorLaw.Cut f (0 : ℝ) (2 : ℝ) (-1) (2 : ℝ) (1 : ℝ) (1 : ℝ) →
    AnchorLaw.Needs f (0 : ℝ) (2 : ℝ) (2 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro f  c0 c1 drift K hf
  exact AnchorLaw.both (s := (2 : ℝ)) (t := (2 : ℝ)) hf c0 c1 (by norm_num [AnchorLaw.Endpoint])

theorem constraints : (claim0 ∧ claim1) :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms AnchorLaw.psd
#print axioms AnchorLaw.eigenBounds
#print axioms AnchorLaw.active
#print axioms AnchorLaw.repeated
#print axioms AnchorLaw.mixed
#print axioms AnchorLaw.variation
#print axioms AnchorLaw.mass
#print axioms AnchorLaw.speed
#print axioms AnchorLaw.weighted
#print axioms AnchorLaw.filtered
#print axioms AnchorLaw.radius
#print axioms AnchorLaw.strip
#print axioms AnchorLaw.rate
#print axioms AnchorLaw.both
#print axioms AnchorLaw.exclude
#print axioms AnchorLaw.required
#print axioms AnchorLaw.transfer
#print axioms AnchorLaw.duration
#print axioms AnchorLaw.measured
#print axioms AnchorLaw.limited
