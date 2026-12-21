-- Sufficient polynomial identities in the selected chart after substitution.
-- Tensor construction, clearing denominators and elimination are external.
import PhysicsCAS

namespace Generated
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem coupled
    (p_B p_r : ℝ) :
    -- metric(t,t), cleared denominator (B**2*r**2 + 8)**4
    ((-2048 : ℝ) * (p_B ^ 2)) + ((2048 : ℝ) * (p_B ^ 2)) = 0 ∧
    -- metric(r,r), cleared denominator (B**2*r**2 + 8)**4
    ((2048 : ℝ) * (p_B ^ 2)) + ((-2048 : ℝ) * (p_B ^ 2)) = 0 ∧
    -- metric(z,z), cleared denominator (B**2*r**2 + 8)**4
    ((-2048 : ℝ) * (p_B ^ 2)) + ((2048 : ℝ) * (p_B ^ 2)) = 0 ∧
    -- metric(p,p), cleared denominator (B**2*r**2 + 8)**4
    ((2048 : ℝ) * (p_B ^ 2)) + ((-2048 : ℝ) * (p_B ^ 2)) = 0 ∧
    -- maxwell(p), cleared denominator r**2*(B**2*r**2 + 8)**3
    ((-64 : ℝ) * p_B * ((8 : ℝ) + ((5 : ℝ) * (p_B ^ 2) * (p_r ^ 2)))) + ((64 : ℝ) * p_B * ((8 : ℝ) + ((5 : ℝ) * (p_B ^ 2) * (p_r ^ 2)))) = 0 := by
  constructor
  · ring1
  constructor
  · ring1
  constructor
  · ring1
  constructor
  · ring1
  ring1

end Generated
#print axioms Generated.coupled
