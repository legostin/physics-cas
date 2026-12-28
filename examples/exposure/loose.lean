-- Barrier and window comparisons, directional and Planck coefficient bounds.
-- The spectral envelopes, dynamics reduction and source measurements are external.
import PhysicsCAS.Exposure

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxRecDepth 16000

def claim0 : Prop :=
  0 < (110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000:ℚ) ∧
  0 < (1925428548989654428354350405704960077362735211240231984137692963708879060301023682478575694157796850918414015811851623338679301449913062270966621/19440075883831189782396629614286687184696045357520094531048657742142677307128906250000000000000000000000000000000000000000000000000000000:ℚ) ∧
  0 < (1/200:ℚ)

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

theorem constraints : claim0 :=
  check0

end Generated
#print axioms Generated.constraints
#print axioms VirialLaw.clockHessian
#print axioms VirialLaw.modeForce
#print axioms VirialLaw.noExit
#print axioms VirialLaw.secant
#print axioms VirialLaw.weight
#print axioms CasimirLaw.majorant
#print axioms ExposureLaw.chord
#print axioms ExposureLaw.taylor
#print axioms ExposureLaw.absorb
#print axioms ExposureLaw.share
#print axioms ExposureLaw.cross
#print axioms ExposureLaw.phaseWork
#print axioms ExposureLaw.diagonal
#print axioms ExposureLaw.gradient
#print axioms ExposureLaw.signal
#print axioms ExposureLaw.ellipse
#print axioms ExposureLaw.fit
#print axioms ExposureLaw.cut
#print axioms ExposureLaw.direction
#print axioms ExposureLaw.reduced
#print axioms ExposureLaw.exposure
#print axioms ExposureLaw.byParts
#print axioms ExposureLaw.ellipseForce
#print axioms ExposureLaw.mixture
