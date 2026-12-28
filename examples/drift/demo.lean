-- Arithmetic of every covered interval, moment signs and trajectory limits.
-- Input reduction, spectrum and the compiled trigonometric bounds are external.
import PhysicsCAS.Drift

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxRecDepth 16000

def claim0 : Prop :=
  (1:ℚ) < (3:ℚ) ∧
  0 ≤ (0:ℚ)

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  DriftLaw.sweep 999000 1001000 [
   ⟨1001000, 46793074484551722327, 3141592653589794, 1, 1, 1, 0⟩] = true

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  (1000/1001:ℚ) = 1/(1.001:ℚ) ∧
  (1000/999:ℚ) = 1/(0.999:ℚ) ∧
  (1000/999:ℚ) = (1000/999:ℚ)

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  DriftLaw.sweep 999000 1001000 [
   ⟨1001000, 46793074484551722327, 3141592653589794, 1, 1, 1, 0⟩] = true

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

theorem constraints : ((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) :=
  ⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms EvolveLaw.displacement
#print axioms VirialLaw.noExit
#print axioms VirialLaw.clockHessian
#print axioms VirialLaw.contrast
#print axioms ExposureLaw.chord
#print axioms ExposureLaw.taylor
#print axioms PendulumLaw.cap
#print axioms PendulumLaw.chebyshev
#print axioms DriftLaw.kernel
#print axioms DriftLaw.driven
#print axioms DriftLaw.antipodes
#print axioms DriftLaw.phasor
#print axioms DriftLaw.sharpen
#print axioms DriftLaw.curvature
#print axioms DriftLaw.direct
#print axioms DriftLaw.softening
#print axioms DriftLaw.drive
#print axioms DriftLaw.quadratures
#print axioms DriftLaw.cubicScale
#print axioms DriftLaw.energyScale
#print axioms DriftLaw.sign
#print axioms DriftLaw.eliminate
#print axioms DriftLaw.dual
#print axioms DriftLaw.extendBand
#print axioms DriftLaw.pair
#print axioms DriftLaw.recenter
#print axioms DriftLaw.cover
