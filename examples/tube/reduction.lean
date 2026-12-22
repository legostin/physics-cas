-- Sufficient polynomial identities in the selected chart after substitution.
-- Tensor construction, clearing denominators and elimination are external.
import PhysicsCAS

namespace Generated
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem coupled
    (p_e p_f0 p_f1 p_f2 p_f3 p_h0 p_h1 p_k0 p_l p_m p_y : ℝ) :
    -- induction, cleared denominator 1
    p_m + ((-1 : ℝ) * p_m) = 0 ∧
    -- metric(t,t), cleared denominator 2*f0**4*h0
    ((-8 : ℝ) * p_h0 * p_l * (((-1 : ℝ) + p_y) ^ 4) * (((-1 : ℝ) * p_f0) + (p_f1 * p_y)) * (((-1 : ℝ) * p_f0) + ((-1 : ℝ) * p_f1) + (p_f1 * p_y))) + ((8 : ℝ) * p_f0 * p_f2 * p_h0 * p_l * p_y * (((-1 : ℝ) + p_y) ^ 5)) + ((((-1 : ℝ) + p_y) ^ 4) * ((p_m ^ 2) + ((p_e ^ 2) * (p_h0 ^ 2)))) + ((-1 : ℝ) * (((-1 : ℝ) + p_y) ^ 4) * ((p_m ^ 2) + ((p_e ^ 2) * (p_h0 ^ 2)) + ((-8 : ℝ) * p_h0 * p_l * (p_f0 ^ 2)) + ((-8 : ℝ) * p_f0 * p_f1 * p_h0 * p_l) + ((-8 : ℝ) * p_h0 * p_l * (p_f1 ^ 2) * (p_y ^ 2)) + ((8 : ℝ) * p_h0 * p_l * p_y * (p_f1 ^ 2)) + ((-8 : ℝ) * p_f0 * p_f2 * p_h0 * p_l * p_y) + ((8 : ℝ) * p_f0 * p_f2 * p_h0 * p_l * (p_y ^ 2)) + ((16 : ℝ) * p_f0 * p_f1 * p_h0 * p_l * p_y))) = 0 ∧
    -- metric(y,y), cleared denominator 2*f0**4*h0
    ((8 : ℝ) * p_h0 * p_l * (((-1 : ℝ) + p_y) ^ 4) * (((-1 : ℝ) * p_f0) + (p_f1 * p_y)) * (((-1 : ℝ) * p_f0) + ((-1 : ℝ) * p_f1) + (p_f1 * p_y))) + ((-8 : ℝ) * p_f0 * p_f2 * p_h0 * p_l * p_y * (((-1 : ℝ) + p_y) ^ 5)) + ((-1 : ℝ) * (((-1 : ℝ) + p_y) ^ 4) * ((p_m ^ 2) + ((p_e ^ 2) * (p_h0 ^ 2)))) + ((((-1 : ℝ) + p_y) ^ 4) * ((p_m ^ 2) + ((p_e ^ 2) * (p_h0 ^ 2)) + ((-8 : ℝ) * p_h0 * p_l * (p_f0 ^ 2)) + ((-8 : ℝ) * p_f0 * p_f1 * p_h0 * p_l) + ((-8 : ℝ) * p_h0 * p_l * (p_f1 ^ 2) * (p_y ^ 2)) + ((8 : ℝ) * p_h0 * p_l * p_y * (p_f1 ^ 2)) + ((-8 : ℝ) * p_f0 * p_f2 * p_h0 * p_l * p_y) + ((8 : ℝ) * p_f0 * p_f2 * p_h0 * p_l * (p_y ^ 2)) + ((16 : ℝ) * p_f0 * p_f1 * p_h0 * p_l * p_y))) = 0 ∧
    -- metric(z,z), cleared denominator 2*f0**4*h0
    ((-8 : ℝ) * p_h0 * p_l * (((-1 : ℝ) + p_y) ^ 4) * (((-1 : ℝ) * p_f0) + (p_f1 * p_y)) * (((-1 : ℝ) * p_f0) + ((-1 : ℝ) * p_f1) + (p_f1 * p_y))) + ((8 : ℝ) * p_f0 * p_f2 * p_h0 * p_l * p_y * (((-1 : ℝ) + p_y) ^ 5)) + ((((-1 : ℝ) + p_y) ^ 4) * ((p_m ^ 2) + ((p_e ^ 2) * (p_h0 ^ 2)))) + ((-1 : ℝ) * (((-1 : ℝ) + p_y) ^ 4) * ((p_m ^ 2) + ((p_e ^ 2) * (p_h0 ^ 2)) + ((-8 : ℝ) * p_h0 * p_l * (p_f0 ^ 2)) + ((-8 : ℝ) * p_f0 * p_f1 * p_h0 * p_l) + ((-8 : ℝ) * p_h0 * p_l * (p_f1 ^ 2) * (p_y ^ 2)) + ((8 : ℝ) * p_h0 * p_l * p_y * (p_f1 ^ 2)) + ((-8 : ℝ) * p_f0 * p_f2 * p_h0 * p_l * p_y) + ((8 : ℝ) * p_f0 * p_f2 * p_h0 * p_l * (p_y ^ 2)) + ((16 : ℝ) * p_f0 * p_f1 * p_h0 * p_l * p_y))) = 0 ∧
    -- metric(p,p), cleared denominator 2*f0**4*h0
    ((-8 : ℝ) * p_h0 * p_l * (((-1 : ℝ) + p_y) ^ 4) * (((-1 : ℝ) * (p_f0 ^ 2)) + (p_y * (p_f1 ^ 2)) + ((-1 : ℝ) * p_f0 * p_f1) + ((-1 : ℝ) * (p_f1 ^ 2) * (p_y ^ 2)) + ((-2 : ℝ) * p_f0 * p_f2 * p_y) + ((2 : ℝ) * p_f0 * p_f1 * p_y) + ((2 : ℝ) * p_f0 * p_f2 * (p_y ^ 2)))) + ((8 : ℝ) * p_f0 * p_f2 * p_h0 * p_l * p_y * (((-1 : ℝ) + p_y) ^ 5)) + ((-1 : ℝ) * (((-1 : ℝ) + p_y) ^ 4) * ((p_m ^ 2) + ((p_e ^ 2) * (p_h0 ^ 2)))) + ((((-1 : ℝ) + p_y) ^ 4) * ((p_m ^ 2) + ((p_e ^ 2) * (p_h0 ^ 2)) + ((-8 : ℝ) * p_h0 * p_l * (p_f0 ^ 2)) + ((-8 : ℝ) * p_f0 * p_f1 * p_h0 * p_l) + ((-8 : ℝ) * p_h0 * p_l * (p_f1 ^ 2) * (p_y ^ 2)) + ((8 : ℝ) * p_h0 * p_l * p_y * (p_f1 ^ 2)) + ((-8 : ℝ) * p_f0 * p_f2 * p_h0 * p_l * p_y) + ((8 : ℝ) * p_f0 * p_f2 * p_h0 * p_l * (p_y ^ 2)) + ((16 : ℝ) * p_f0 * p_f1 * p_h0 * p_l * p_y))) = 0 ∧
    -- maxwell(p), cleared denominator f0**3
    ((-4 : ℝ) * p_l * p_m * (((-1 : ℝ) + p_y) ^ 3) * (((-1 : ℝ) * p_f1) + ((-2 : ℝ) * p_f0) + (p_f1 * p_y))) + ((4 : ℝ) * p_l * p_m * (((-1 : ℝ) + p_y) ^ 3) * (((-1 : ℝ) * p_f1) + ((-2 : ℝ) * p_f0) + (p_f1 * p_y))) = 0 ∧
    -- scalar, cleared denominator 2*f0**4*h0**2
    ((16 : ℝ) * p_f0 * p_f2 * p_l * (p_h0 ^ 2) * (((-1 : ℝ) + p_y) ^ 4) * ((-1 : ℝ) + ((2 : ℝ) * p_y))) + ((8 : ℝ) * p_l * p_y * (p_h0 ^ 2) * (((-1 : ℝ) + p_y) ^ 5) * ((p_f0 * p_f3) + ((-1 : ℝ) * p_f1 * p_f2))) + (p_h1 * (((-1 : ℝ) + p_y) ^ 4) * (p_m + (p_e * p_h0)) * (((-1 : ℝ) * p_m) + (p_e * p_h0))) + ((-1 : ℝ) * (((-1 : ℝ) + p_y) ^ 4) * (((-1 : ℝ) * p_h1 * (p_m ^ 2)) + (p_h1 * (p_e ^ 2) * (p_h0 ^ 2)) + ((-16 : ℝ) * p_f0 * p_f2 * p_l * (p_h0 ^ 2)) + ((-8 : ℝ) * p_f0 * p_f3 * p_l * p_y * (p_h0 ^ 2)) + ((-8 : ℝ) * p_f1 * p_f2 * p_l * (p_h0 ^ 2) * (p_y ^ 2)) + ((8 : ℝ) * p_f0 * p_f3 * p_l * (p_h0 ^ 2) * (p_y ^ 2)) + ((8 : ℝ) * p_f1 * p_f2 * p_l * p_y * (p_h0 ^ 2)) + ((32 : ℝ) * p_f0 * p_f2 * p_l * p_y * (p_h0 ^ 2)))) = 0 ∧
    -- isolate K, cleared denominator 2*f0**4*h0
    ((-8 : ℝ) * p_h0 * p_l * (((-1 : ℝ) + p_y) ^ 4) * (((-1 : ℝ) * p_f0) + (p_f1 * p_y)) * (((-1 : ℝ) * p_f0) + ((-1 : ℝ) * p_f1) + (p_f1 * p_y))) + ((-4 : ℝ) * p_h0 * p_k0 * p_l * p_y * (p_f0 ^ 2) * (((-1 : ℝ) + p_y) ^ 5)) + ((((-1 : ℝ) + p_y) ^ 4) * ((p_m ^ 2) + ((p_e ^ 2) * (p_h0 ^ 2)))) + ((-8 : ℝ) * p_h0 * p_l * (((-1 : ℝ) + p_y) ^ 4) * (((-1 : ℝ) * (p_f0 ^ 2)) + (p_y * (p_f1 ^ 2)) + ((-1 : ℝ) * p_f0 * p_f1) + ((-1 : ℝ) * (p_f1 ^ 2) * (p_y ^ 2)) + ((-2 : ℝ) * p_f0 * p_f2 * p_y) + ((2 : ℝ) * p_f0 * p_f1 * p_y) + ((2 : ℝ) * p_f0 * p_f2 * (p_y ^ 2)))) + ((-4 : ℝ) * p_h0 * p_k0 * p_l * p_y * (p_f0 ^ 2) * (((-1 : ℝ) + p_y) ^ 5)) + ((-1 : ℝ) * (((-1 : ℝ) + p_y) ^ 4) * ((p_m ^ 2) + ((p_e ^ 2) * (p_h0 ^ 2)))) + ((8 : ℝ) * p_f0 * p_h0 * p_l * p_y * (((-1 : ℝ) + p_y) ^ 5) * (((2 : ℝ) * p_f2) + (p_f0 * p_k0))) = 0 := by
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
  constructor
  · ring1
  constructor
  · ring1
  ring1

end Generated
#print axioms Generated.coupled
