-- Sufficient polynomial identities in the selected chart after substitution.
-- Tensor construction, clearing denominators and elimination are external.
import PhysicsCAS

namespace Generated
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem coupled
    (p_H p_L p_M p_P p_Q p_a4 p_r : ℝ)
    (h0 : ((p_L * (p_M ^ 2)) + ((-18 : ℝ) * p_a4 * (p_P ^ 2)) + ((-18 : ℝ) * p_a4 * (p_Q ^ 2)) + ((36 : ℝ) * p_a4 * (p_M ^ 2))) = 0)
    (h1 : ((p_H ^ 2) + ((-6 : ℝ) * (p_M ^ 2)) + ((3 : ℝ) * (p_P ^ 2)) + ((3 : ℝ) * (p_Q ^ 2))) = 0) :
    -- metric(v,v), cleared denominator 6*r**4*(-M + r)**4
    ((-1 : ℝ) * ((p_r + ((-1 : ℝ) * p_M)) ^ 2) * ((p_M ^ 2) + (p_L * (p_r ^ 4))) * (((-1 : ℝ) * (p_H ^ 2)) + ((6 : ℝ) * (p_M ^ 2)) + ((6 : ℝ) * (p_r ^ 2)) + ((-12 : ℝ) * p_M * p_r))) + ((2 : ℝ) * p_r * (p_H ^ 2) * (((-1 : ℝ) * (p_M ^ 3)) + ((-1 : ℝ) * (p_r ^ 3)) + (p_M * (p_r ^ 2)) + (p_r * (p_M ^ 2)) + (p_L * p_M * (p_r ^ 4)))) + ((p_r ^ 2) * (((3 : ℝ) * (p_H ^ 2) * (p_M ^ 2)) + ((3 : ℝ) * (p_H ^ 2) * (p_r ^ 2)) + ((6 : ℝ) * p_L * (p_r ^ 6)) + ((-1 : ℝ) * p_L * (p_H ^ 2) * (p_r ^ 4)) + ((-24 : ℝ) * p_L * p_M * (p_r ^ 5)) + ((-24 : ℝ) * p_L * (p_M ^ 3) * (p_r ^ 3)) + ((-6 : ℝ) * p_M * p_r * (p_H ^ 2)) + ((6 : ℝ) * p_L * (p_M ^ 4) * (p_r ^ 2)) + ((6 : ℝ) * p_a4 * (p_H ^ 4) * (p_r ^ 2)) + ((36 : ℝ) * p_L * (p_M ^ 2) * (p_r ^ 4)))) + ((3 : ℝ) * ((p_r + ((-1 : ℝ) * p_M)) ^ 4) * ((p_P ^ 2) + (p_Q ^ 2))) = 0 ∧
    -- metric(v,r), cleared denominator (-M + r)**4
    (p_H ^ 2) + ((-1 : ℝ) * (p_H ^ 2)) = 0 ∧
    -- maxwell(v), cleared denominator r**3
    ((2 : ℝ) * p_Q) + ((-2 : ℝ) * p_Q) = 0 ∧
    -- metric(r,r), cleared denominator 6*r**4*(-M + r)**4
    ((-1 : ℝ) * ((p_r + ((-1 : ℝ) * p_M)) ^ 2) * ((p_M ^ 2) + (p_L * (p_r ^ 4))) * (((-1 : ℝ) * (p_H ^ 2)) + ((6 : ℝ) * (p_M ^ 2)) + ((6 : ℝ) * (p_r ^ 2)) + ((-12 : ℝ) * p_M * p_r))) + ((-2 : ℝ) * p_r * (p_H ^ 2) * (p_r + ((-1 : ℝ) * p_M)) * (((-1 : ℝ) * (p_M ^ 2)) + ((-2 : ℝ) * (p_r ^ 2)) + (p_L * (p_r ^ 4)) + ((3 : ℝ) * p_M * p_r))) + ((p_r ^ 2) * (((-3 : ℝ) * (p_H ^ 2) * (p_M ^ 2)) + ((-3 : ℝ) * (p_H ^ 2) * (p_r ^ 2)) + ((6 : ℝ) * p_L * (p_r ^ 6)) + (p_L * (p_H ^ 2) * (p_r ^ 4)) + ((-24 : ℝ) * p_L * p_M * (p_r ^ 5)) + ((-24 : ℝ) * p_L * (p_M ^ 3) * (p_r ^ 3)) + ((6 : ℝ) * p_L * (p_M ^ 4) * (p_r ^ 2)) + ((6 : ℝ) * p_M * p_r * (p_H ^ 2)) + ((6 : ℝ) * p_a4 * (p_H ^ 4) * (p_r ^ 2)) + ((36 : ℝ) * p_L * (p_M ^ 2) * (p_r ^ 4)))) + ((3 : ℝ) * ((p_r + ((-1 : ℝ) * p_M)) ^ 4) * ((p_P ^ 2) + (p_Q ^ 2))) = 0 ∧
    -- metric(z,z), cleared denominator 6*r**4*(-M + r)**4
    ((-1 : ℝ) * ((p_r + ((-1 : ℝ) * p_M)) ^ 2) * (((-1 : ℝ) * (p_M ^ 2)) + (p_L * (p_r ^ 4))) * (((-1 : ℝ) * (p_H ^ 2)) + ((6 : ℝ) * (p_M ^ 2)) + ((6 : ℝ) * (p_r ^ 2)) + ((-12 : ℝ) * p_M * p_r))) + ((2 : ℝ) * p_r * (p_H ^ 2) * ((p_M ^ 3) + ((-2 : ℝ) * (p_r ^ 3)) + ((-4 : ℝ) * p_r * (p_M ^ 2)) + ((5 : ℝ) * p_M * (p_r ^ 2)) + (p_L * p_M * (p_r ^ 4)))) + ((p_r ^ 2) * (((3 : ℝ) * (p_H ^ 2) * (p_M ^ 2)) + ((3 : ℝ) * (p_H ^ 2) * (p_r ^ 2)) + ((6 : ℝ) * p_L * (p_r ^ 6)) + ((-1 : ℝ) * p_L * (p_H ^ 2) * (p_r ^ 4)) + ((-24 : ℝ) * p_L * p_M * (p_r ^ 5)) + ((-24 : ℝ) * p_L * (p_M ^ 3) * (p_r ^ 3)) + ((-6 : ℝ) * p_M * p_r * (p_H ^ 2)) + ((6 : ℝ) * p_L * (p_M ^ 4) * (p_r ^ 2)) + ((6 : ℝ) * p_a4 * (p_H ^ 4) * (p_r ^ 2)) + ((36 : ℝ) * p_L * (p_M ^ 2) * (p_r ^ 4)))) + ((-3 : ℝ) * ((p_r + ((-1 : ℝ) * p_M)) ^ 4) * ((p_P ^ 2) + (p_Q ^ 2))) = 0 ∧
    -- metric(p,p), cleared denominator 6*r**4*(-M + r)**4
    ((-1 : ℝ) * ((p_r + ((-1 : ℝ) * p_M)) ^ 2) * (((-1 : ℝ) * (p_M ^ 2)) + (p_L * (p_r ^ 4))) * (((-1 : ℝ) * (p_H ^ 2)) + ((6 : ℝ) * (p_M ^ 2)) + ((6 : ℝ) * (p_r ^ 2)) + ((-12 : ℝ) * p_M * p_r))) + ((2 : ℝ) * p_r * (p_H ^ 2) * ((p_M ^ 3) + ((-2 : ℝ) * (p_r ^ 3)) + ((-4 : ℝ) * p_r * (p_M ^ 2)) + ((5 : ℝ) * p_M * (p_r ^ 2)) + (p_L * p_M * (p_r ^ 4)))) + ((p_r ^ 2) * (((3 : ℝ) * (p_H ^ 2) * (p_M ^ 2)) + ((3 : ℝ) * (p_H ^ 2) * (p_r ^ 2)) + ((6 : ℝ) * p_L * (p_r ^ 6)) + ((-1 : ℝ) * p_L * (p_H ^ 2) * (p_r ^ 4)) + ((-24 : ℝ) * p_L * p_M * (p_r ^ 5)) + ((-24 : ℝ) * p_L * (p_M ^ 3) * (p_r ^ 3)) + ((-6 : ℝ) * p_M * p_r * (p_H ^ 2)) + ((6 : ℝ) * p_L * (p_M ^ 4) * (p_r ^ 2)) + ((6 : ℝ) * p_a4 * (p_H ^ 4) * (p_r ^ 2)) + ((36 : ℝ) * p_L * (p_M ^ 2) * (p_r ^ 4)))) + ((-3 : ℝ) * ((p_r + ((-1 : ℝ) * p_M)) ^ 4) * ((p_P ^ 2) + (p_Q ^ 2))) = 0 ∧
    -- scalar, cleared denominator 3*(-M + r)**3
    ((2 : ℝ) * p_H * p_L * p_r * (p_r + ((-2 : ℝ) * p_M))) + ((-2 : ℝ) * p_H * p_L * ((p_r + ((-1 : ℝ) * p_M)) ^ 2)) + ((-12 : ℝ) * p_a4 * (p_H ^ 3)) = 0 := by
  constructor
  · linear_combination ((p_H ^ 2) * (p_r ^ 4)) * h0 + ((p_M ^ 4) + (p_r ^ 4) + ((-4 : ℝ) * p_M * (p_r ^ 3)) + ((-4 : ℝ) * p_r * (p_M ^ 3)) + ((6 : ℝ) * (p_M ^ 2) * (p_r ^ 2)) + ((6 : ℝ) * p_a4 * (p_H ^ 2) * (p_r ^ 4))) * h1
  constructor
  · ring1
  constructor
  · ring1
  constructor
  · linear_combination ((p_H ^ 2) * (p_r ^ 4)) * h0 + ((p_M ^ 4) + (p_r ^ 4) + ((-4 : ℝ) * p_M * (p_r ^ 3)) + ((-4 : ℝ) * p_r * (p_M ^ 3)) + ((6 : ℝ) * (p_M ^ 2) * (p_r ^ 2)) + ((6 : ℝ) * p_a4 * (p_H ^ 2) * (p_r ^ 4))) * h1
  constructor
  · linear_combination ((p_H ^ 2) * (p_r ^ 4)) * h0 + (((-1 : ℝ) * (p_M ^ 4)) + ((-1 : ℝ) * (p_r ^ 4)) + ((-6 : ℝ) * (p_M ^ 2) * (p_r ^ 2)) + ((4 : ℝ) * p_M * (p_r ^ 3)) + ((4 : ℝ) * p_r * (p_M ^ 3)) + ((6 : ℝ) * p_a4 * (p_H ^ 2) * (p_r ^ 4))) * h1
  constructor
  · linear_combination ((p_H ^ 2) * (p_r ^ 4)) * h0 + (((-1 : ℝ) * (p_M ^ 4)) + ((-1 : ℝ) * (p_r ^ 4)) + ((-6 : ℝ) * (p_M ^ 2) * (p_r ^ 2)) + ((4 : ℝ) * p_M * (p_r ^ 3)) + ((4 : ℝ) * p_r * (p_M ^ 3)) + ((6 : ℝ) * p_a4 * (p_H ^ 2) * (p_r ^ 4))) * h1
  linear_combination ((-2 : ℝ) * p_H) * h0 + ((-12 : ℝ) * p_H * p_a4) * h1

end Generated
#print axioms Generated.coupled
