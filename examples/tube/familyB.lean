-- Sufficient polynomial identities in the selected chart after substitution.
-- Tensor construction, clearing denominators and elimination are external.
import PhysicsCAS

namespace Generated
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem coupled
    (p_b p_q p_y : ℝ) :
    -- metric(t,t), cleared denominator 2*(b + 1)*(b*y**2 - b*y - 1)**4
    ((-1 : ℝ) * (p_q ^ 2) * (((-1 : ℝ) + p_y) ^ 4) * ((1 : ℝ) + (p_b * (p_y ^ 2))) * ((1 : ℝ) + p_b + (p_b * (p_y ^ 2)) + ((-2 : ℝ) * p_b * p_y))) + ((2 : ℝ) * p_b * p_y * (p_q ^ 2) * (((-1 : ℝ) + p_y) ^ 5) * ((-1 : ℝ) + (p_b * (p_y ^ 2)) + ((-1 : ℝ) * p_b * p_y))) + ((-1 : ℝ) * (p_q ^ 2) * (((-1 : ℝ) + p_y) ^ 4) * ((-1 : ℝ) + ((-1 : ℝ) * p_b) + ((p_b ^ 2) * (p_y ^ 2)) + ((p_b ^ 2) * (p_y ^ 4)) + ((-4 : ℝ) * p_b * (p_y ^ 2)) + ((-2 : ℝ) * (p_b ^ 2) * (p_y ^ 3)) + ((4 : ℝ) * p_b * p_y))) = 0 ∧
    -- metric(y,y), cleared denominator 2*(b + 1)*(b*y**2 - b*y - 1)**4
    ((p_q ^ 2) * (((-1 : ℝ) + p_y) ^ 4) * ((1 : ℝ) + (p_b * (p_y ^ 2))) * ((1 : ℝ) + p_b + (p_b * (p_y ^ 2)) + ((-2 : ℝ) * p_b * p_y))) + ((-2 : ℝ) * p_b * p_y * (p_q ^ 2) * (((-1 : ℝ) + p_y) ^ 5) * ((-1 : ℝ) + (p_b * (p_y ^ 2)) + ((-1 : ℝ) * p_b * p_y))) + ((p_q ^ 2) * (((-1 : ℝ) + p_y) ^ 4) * ((-1 : ℝ) + ((-1 : ℝ) * p_b) + ((p_b ^ 2) * (p_y ^ 2)) + ((p_b ^ 2) * (p_y ^ 4)) + ((-4 : ℝ) * p_b * (p_y ^ 2)) + ((-2 : ℝ) * (p_b ^ 2) * (p_y ^ 3)) + ((4 : ℝ) * p_b * p_y))) = 0 ∧
    -- metric(z,z), cleared denominator 2*(b + 1)*(b*y**2 - b*y - 1)**4
    ((-1 : ℝ) * (p_q ^ 2) * (((-1 : ℝ) + p_y) ^ 4) * ((1 : ℝ) + (p_b * (p_y ^ 2))) * ((1 : ℝ) + p_b + (p_b * (p_y ^ 2)) + ((-2 : ℝ) * p_b * p_y))) + ((2 : ℝ) * p_b * p_y * (p_q ^ 2) * (((-1 : ℝ) + p_y) ^ 5) * ((-1 : ℝ) + (p_b * (p_y ^ 2)) + ((-1 : ℝ) * p_b * p_y))) + ((-1 : ℝ) * (p_q ^ 2) * (((-1 : ℝ) + p_y) ^ 4) * ((-1 : ℝ) + ((-1 : ℝ) * p_b) + ((p_b ^ 2) * (p_y ^ 2)) + ((p_b ^ 2) * (p_y ^ 4)) + ((-4 : ℝ) * p_b * (p_y ^ 2)) + ((-2 : ℝ) * (p_b ^ 2) * (p_y ^ 3)) + ((4 : ℝ) * p_b * p_y))) = 0 ∧
    -- metric(p,p), cleared denominator 2*(b + 1)*(b*y**2 - b*y - 1)**4
    ((-1 : ℝ) * (p_q ^ 2) * (((-1 : ℝ) + p_y) ^ 4) * ((-1 : ℝ) + ((-1 : ℝ) * p_b) + ((-6 : ℝ) * p_b * (p_y ^ 2)) + ((-6 : ℝ) * (p_b ^ 2) * (p_y ^ 3)) + ((3 : ℝ) * (p_b ^ 2) * (p_y ^ 2)) + ((3 : ℝ) * (p_b ^ 2) * (p_y ^ 4)) + ((6 : ℝ) * p_b * p_y))) + ((2 : ℝ) * p_b * p_y * (p_q ^ 2) * (((-1 : ℝ) + p_y) ^ 5) * ((-1 : ℝ) + (p_b * (p_y ^ 2)) + ((-1 : ℝ) * p_b * p_y))) + ((p_q ^ 2) * (((-1 : ℝ) + p_y) ^ 4) * ((-1 : ℝ) + ((-1 : ℝ) * p_b) + ((p_b ^ 2) * (p_y ^ 2)) + ((p_b ^ 2) * (p_y ^ 4)) + ((-4 : ℝ) * p_b * (p_y ^ 2)) + ((-2 : ℝ) * (p_b ^ 2) * (p_y ^ 3)) + ((4 : ℝ) * p_b * p_y))) = 0 ∧
    -- maxwell(p), cleared denominator 2*(b + 1)*(b*y**2 - b*y - 1)**3
    ((p_q ^ 3) * (((-1 : ℝ) + p_y) ^ 3) * ((-2 : ℝ) + ((-1 : ℝ) * p_b) + (p_b * p_y))) + ((-1 : ℝ) * (p_q ^ 3) * (((-1 : ℝ) + p_y) ^ 3) * ((-2 : ℝ) + ((-1 : ℝ) * p_b) + (p_b * p_y))) = 0 ∧
    -- scalar, cleared denominator (b + 1)*(b*y**2 - b*y - 1)**4
    ((2 : ℝ) * p_b * (p_q ^ 2) * (((-1 : ℝ) + p_y) ^ 4) * ((-1 : ℝ) + ((2 : ℝ) * p_y)) * ((-1 : ℝ) + (p_b * (p_y ^ 2)) + ((-1 : ℝ) * p_b * p_y))) + ((-1 : ℝ) * p_y * (p_b ^ 2) * (p_q ^ 2) * (((-1 : ℝ) + p_y) ^ 5) * ((-1 : ℝ) + ((2 : ℝ) * p_y))) + ((-1 : ℝ) * p_b * (p_q ^ 2) * (((-1 : ℝ) + p_y) ^ 4) * ((-1 : ℝ) + ((2 : ℝ) * p_y)) * ((-2 : ℝ) + (p_b * (p_y ^ 2)) + ((-1 : ℝ) * p_b * p_y))) = 0 := by
  constructor
  · ring1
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
