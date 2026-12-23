-- Compiled matrix inequalities or radial samples. Geometry and root isolation are external.
import PhysicsCAS.Causality

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (-285/293 : ℝ)^2 + (-68/293 : ℝ)^2 + (0 : ℝ)^2 = 1 ∧ (1 : ℝ) * (-96016/429245 : ℝ) * (-96016/429245 : ℝ) + (1 : ℝ) * (80484/85849 : ℝ) * (80484/85849 : ℝ) + (1 : ℝ) * (1 : ℝ) * (1 : ℝ) + (-9/10 : ℝ) * ((68/293 : ℝ)*(-96016/429245 : ℝ) + (-285/293 : ℝ)*(80484/85849 : ℝ)) * ((68/293 : ℝ)*(-96016/429245 : ℝ) + (-285/293 : ℝ)*(80484/85849 : ℝ)) + (-4/25 : ℝ) * ((68/293 : ℝ)*(-96016/429245 : ℝ) + (-285/293 : ℝ)*(80484/85849 : ℝ)) * ((-285/293 : ℝ)*(1 : ℝ)) + (-4/25 : ℝ) * ((68/293 : ℝ)*(-96016/429245 : ℝ) + (-285/293 : ℝ)*(80484/85849 : ℝ)) * ((-68/293 : ℝ)*(1 : ℝ)) + (-9/10 : ℝ) * ((-285/293 : ℝ)*(1 : ℝ)) * ((-285/293 : ℝ)*(1 : ℝ)) + (-4/25 : ℝ) * ((-285/293 : ℝ)*(1 : ℝ)) * ((-68/293 : ℝ)*(1 : ℝ)) + (-9/10 : ℝ) * ((-68/293 : ℝ)*(1 : ℝ)) * ((-68/293 : ℝ)*(1 : ℝ)) = (-622719/21462250 : ℝ) ∧ (-622719/21462250 : ℝ) < 0

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1/3 : ℝ) * (z0^2 + z1^2 + z2^2) ≤ (1 : ℝ) * z0 * z0 + (1 : ℝ) * z1 * z1 + (1 : ℝ) * z2 * z2

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 z2
  apply sub_nonneg.mp
  rw [show ((1 : ℝ) * z0 * z0 + (1 : ℝ) * z1 * z1 + (1 : ℝ) * z2 * z2) - ((1/3 : ℝ) * (z0^2 + z1^2 + z2^2)) = (2/3 : ℝ) * ((1 : ℝ) * z0)^2 + (2/3 : ℝ) * ((1 : ℝ) * z1)^2 + (2/3 : ℝ) * ((1 : ℝ) * z2)^2 by ring]
  positivity

theorem constraints : claim0 ∧ claim1 :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms Causality.trial
#print axioms Causality.scaledTrial
#print axioms Causality.lower
#print axioms Causality.slope
#print axioms Causality.circle
#print axioms Causality.path
#print axioms Causality.cauchy
#print axioms Causality.fibre
#print axioms Causality.realization
