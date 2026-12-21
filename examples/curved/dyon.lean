-- Sufficient polynomial identities in the selected chart after substitution.
-- Tensor construction, clearing denominators and elimination are external.
import PhysicsCAS

namespace Generated
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem coupled
    (p_L p_P p_Q p_r : ℝ) :
    -- metric(v,v), cleared denominator 2*r**4
    (((-1 : ℝ) * (p_P ^ 2)) + ((-1 : ℝ) * (p_Q ^ 2)) + ((-2 : ℝ) * p_L * (p_r ^ 4))) + ((2 : ℝ) * p_L * (p_r ^ 4)) + ((p_P ^ 2) + (p_Q ^ 2)) = 0 ∧
    -- maxwell(v), cleared denominator r**3
    ((2 : ℝ) * p_Q) + ((-2 : ℝ) * p_Q) = 0 ∧
    -- metric(r,r), cleared denominator 2*r**4
    (((-1 : ℝ) * (p_P ^ 2)) + ((-1 : ℝ) * (p_Q ^ 2)) + ((-2 : ℝ) * p_L * (p_r ^ 4))) + ((2 : ℝ) * p_L * (p_r ^ 4)) + ((p_P ^ 2) + (p_Q ^ 2)) = 0 ∧
    -- metric(z,z), cleared denominator 2*r**4
    ((p_P ^ 2) + (p_Q ^ 2) + ((-2 : ℝ) * p_L * (p_r ^ 4))) + ((2 : ℝ) * p_L * (p_r ^ 4)) + (((-1 : ℝ) * (p_P ^ 2)) + ((-1 : ℝ) * (p_Q ^ 2))) = 0 ∧
    -- metric(p,p), cleared denominator 2*r**4
    ((p_P ^ 2) + (p_Q ^ 2) + ((-2 : ℝ) * p_L * (p_r ^ 4))) + ((2 : ℝ) * p_L * (p_r ^ 4)) + (((-1 : ℝ) * (p_P ^ 2)) + ((-1 : ℝ) * (p_Q ^ 2))) = 0 := by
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
