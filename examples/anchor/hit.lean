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

def claim2 : Prop :=
  ∀ (x y : ℝ → ℝ) (V a b d z drift e : ℝ),
    AnchorLaw.Positive a b d (1 : ℝ) (1 : ℝ) →
    0 ≤ V →
    AnchorLaw.Speed x y V →
    |e| ≤ (1 : ℝ) →
    AnchorLaw.Cut (AnchorLaw.readout x y z drift e) (0 : ℝ) (2 : ℝ) 1 (2 : ℝ) (1 : ℝ) (1 : ℝ) →
    AnchorLaw.Cut (AnchorLaw.readout x y z drift e) (0 : ℝ) (2 : ℝ) (-1) (2 : ℝ) (1 : ℝ) (1 : ℝ) →
    (AnchorLaw.Report x y (1 : ℝ) (0 : ℝ) (1 : ℝ) a b d (1 : ℝ)) →
    (1 : ℝ) ≤ V^2

private theorem check2 : claim2 := by
  unfold claim2
  intro x y V a b d z drift e  h hv sp he c0 c1 sat
  exact AnchorLaw.measured (D := (1 : ℝ)) (k := (1 : ℝ)) (T := (1 : ℝ)) h hv sp he (check1 (AnchorLaw.readout x y z drift e)  c0 c1) sat (by norm_num [AnchorLaw.Test, AnchorLaw.Travel])

def claim3 : Prop :=
  ∀ (x y : ℝ → ℝ) (V a b d z drift e : ℝ),
    AnchorLaw.Positive a b d (1 : ℝ) (1 : ℝ) →
    0 ≤ V →
    AnchorLaw.Speed x y V →
    |e| ≤ (1 : ℝ) →
    AnchorLaw.Cut (AnchorLaw.readout x y z drift e) (0 : ℝ) (2 : ℝ) 1 (2 : ℝ) (1 : ℝ) (1 : ℝ) →
    AnchorLaw.Cut (AnchorLaw.readout x y z drift e) (0 : ℝ) (2 : ℝ) (-1) (2 : ℝ) (1 : ℝ) (1 : ℝ) →
    (AnchorLaw.Report x y (1 : ℝ) (0 : ℝ) (1 : ℝ) a b d (1 : ℝ)) →
    V^2 ≤ (3/4 : ℝ) →
    False

private theorem check3 : claim3 := by
  unfold claim3
  intro x y V a b d z drift e  h hv sp he c0 c1 sat hw
  exact AnchorLaw.limited (D := (1 : ℝ)) (k := (1 : ℝ)) (T := (1 : ℝ)) h hv sp he (check1 (AnchorLaw.readout x y z drift e)  c0 c1) sat hw (by norm_num [AnchorLaw.Test, AnchorLaw.Travel])

def claim4 : Prop :=
  (1 : ℝ) * (1 : ℝ) = (1 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

theorem constraints : ((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) :=
  ⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩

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
