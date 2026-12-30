-- With a fixed mixed entry the gap theorem uses the full exponential.
-- Fourier profiles, identification of flat jets, shells and analytic tails are external.
import PhysicsCAS.Hessian

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

def claim0 : Prop :=
  (1/500:ℚ)*(-1/1310720000000:ℚ) = -(1/655360000000000:ℚ) ∧ (-1/1310720000000:ℚ)≠0 ∧
  0<(1/500:ℚ) ∧
  (1-5*(1/200:ℚ)^2/4)*(1/500:ℚ) > (3*(1/200:ℚ)/4)^2

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  0<(2/5:ℚ) ∧ 0<(2/5:ℚ) ∧
  ¬((5/32:ℚ)*(5/32:ℚ)≤0 ∧ (5/32:ℚ)^2*(2/5:ℚ)=(5/32:ℚ)^2*(2/5:ℚ))

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

theorem constraints : (claim0 ∧ claim1) :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms RadiativeLaw.symmetric
#print axioms Polygon.uniform
#print axioms HessianLaw.combined
#print axioms HessianLaw.radicals
#print axioms HessianLaw.separate
#print axioms HessianLaw.isolated
#print axioms HessianLaw.diagonal
#print axioms HessianLaw.synthesis
#print axioms HessianLaw.scale_mixed
#print axioms HessianLaw.bound
#print axioms HessianLaw.discriminant
#print axioms HessianLaw.split
#print axioms HessianLaw.gap
#print axioms HessianLaw.angle_bound
#print axioms HessianLaw.displacement
