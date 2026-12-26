-- Cuts, extrema and witnesses for the models listed in examples.
-- Action grammar, coverage, input calibration and interpretation are external.
import PhysicsCAS.Origin

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  0 < (3 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  (3 : ℝ) = 2 * (1 : ℝ) + (1 : ℝ) ^ 2

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  ∀ z : ℝ, (-1 : ℝ) * z ≤ (-1 : ℝ) → (1169928059795801535937116560222325749411065429975724216961009499304444338868456519361873621148482498726870216719751771815587000546443109/9867127418873075139069729690163656162299254362604359907196562351213057416623294156666148044230927833515571076920394138945 : ℝ) * z ≤ (61/10 : ℝ) → False

private theorem check2 : claim2 := by
  unfold claim2
  intro z h0 h1
  linarith

theorem constraints : (claim0 ∧ (claim1 ∧ claim2)) :=
  ⟨check0, ⟨check1, check2⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms OriginLaw.kinetic
#print axioms OriginLaw.ratio
#print axioms OriginLaw.band
#print axioms OriginLaw.monotone
#print axioms OriginLaw.gap
#print axioms OriginLaw.envelope
#print axioms OriginLaw.obstruction
#print axioms OriginLaw.common
#print axioms OriginLaw.full
#print axioms OriginLaw.suppressed
