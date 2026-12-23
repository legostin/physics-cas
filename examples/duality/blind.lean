-- Polynomial identities for rational maps or a compiled obstruction.
-- Search completeness, the perturbation model and numerical probes are external.
import PhysicsCAS.Duality

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ x : ℝ, ((135/121 : ℝ)*x^4 + (-2 : ℝ)*x^3 + (1 : ℝ)*x^2 + (-210419/2916000 : ℝ)) * ((-35/11 : ℝ)) = (-11/175 : ℝ) * ((27/49 : ℝ)*((-35/11 : ℝ)*x^1 + (7/3 : ℝ))^4 + (-2 : ℝ)*((-35/11 : ℝ)*x^1 + (7/3 : ℝ))^3 + (1 : ℝ)*((-35/11 : ℝ)*x^1 + (7/3 : ℝ))^2 + (-539/23328 : ℝ)) ∧
    ((72900/14641 : ℝ)*x^6 + (-24030/1331 : ℝ)*x^5 + (3330/121 : ℝ)*x^4 + (-222/11 : ℝ)*x^3 + (30661/5400 : ℝ)*x^2 + (19129/32400 : ℝ)*x^1 + (-210419/486000 : ℝ)) = (-11/175 : ℝ)^2 * ((2916/2401 : ℝ)*((-35/11 : ℝ)*x^1 + (7/3 : ℝ))^6 + (-1026/343 : ℝ)*((-35/11 : ℝ)*x^1 + (7/3 : ℝ))^5 + (180/49 : ℝ)*((-35/11 : ℝ)*x^1 + (7/3 : ℝ))^4 + (-150/7 : ℝ)*((-35/11 : ℝ)*x^1 + (7/3 : ℝ))^3 + (2581/216 : ℝ)*((-35/11 : ℝ)*x^1 + (7/3 : ℝ))^2 + (-77/1296 : ℝ)*((-35/11 : ℝ)*x^1 + (7/3 : ℝ))^1 + (-539/1944 : ℝ))

private theorem check0 : claim0 := by
  unfold claim0
  intro x
  constructor <;> ring

theorem constraints : claim0 :=
  check0

end Generated
#print axioms Generated.constraints
#print axioms Duality.pullback
#print axioms Duality.amplitude
#print axioms Duality.geometry
#print axioms Duality.transport
#print axioms Duality.exterior
#print axioms Duality.angular
#print axioms Duality.cross
#print axioms Duality.selected
#print axioms Duality.ladder
#print axioms Duality.recover
#print axioms Duality.five
#print axioms Duality.identify
