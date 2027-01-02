import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Generated
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

def observations (k w0 w1 w2 w3 w4 : ℝ) : Prop :=
    (1 : ℝ) * w0 = ((1 : ℝ)) ∧
    (0 : ℝ) = ((16 : ℝ) + (-80 : ℝ) * k^1 + (128 : ℝ) * k^2 + (-64 : ℝ) * k^3) ∧
    (4 : ℝ) * w1 + (36 : ℝ) * w3 = ((400 : ℝ) + (-2160 : ℝ) * k^1 + (3456 : ℝ) * k^2 + (-1728 : ℝ) * k^3) ∧
    (1 : ℝ) * w0 + (8/3 : ℝ) * w4 = ((217 : ℝ) + (-920 : ℝ) * k^1 + (1216 : ℝ) * k^2 + (-512 : ℝ) * k^3) ∧
    (1 : ℝ) * w0 + (4 : ℝ) * w1 + (-2 : ℝ) * w2 + (36 : ℝ) * w3 + (24 : ℝ) * w4 = ((729 : ℝ) + (-2916 : ℝ) * k^1 + (3888 : ℝ) * k^2 + (-1728 : ℝ) * k^3) ∧
    (2 : ℝ) * w1 + (2 : ℝ) * w3 = ((144 : ℝ) + (-672 : ℝ) * k^1 + (1024 : ℝ) * k^2 + (-512 : ℝ) * k^3) ∧
    (1 : ℝ) * w0 + (2 : ℝ) * w1 + (1 : ℝ) * w2 + (2 : ℝ) * w3 + (8/3 : ℝ) * w4 = ((245 : ℝ) + (-952 : ℝ) * k^1 + (1216 : ℝ) * k^2 + (-512 : ℝ) * k^3) ∧
    (1 : ℝ) * w0 + (9 : ℝ) * w1 + (1 : ℝ) * w3 + (32/3 : ℝ) * w4 = ((1417 : ℝ) + (-6320 : ℝ) * k^1 + (8960 : ℝ) * k^2 + (-4096 : ℝ) * k^3)

theorem forces (k w0 w1 w2 w3 w4 : ℝ) (h : observations k w0 w1 w2 w3 w4) : ((1 : ℝ)) = 0 := by
  unfold observations at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  linear_combination ((-13514/24367 : ℝ) + (40896/24367 : ℝ) * k^1 + (-34344/24367 : ℝ) * k^2) * h0 + ((-449443/55696 : ℝ) + (2147157/97468 : ℝ) * k^1 + (-377784/24367 : ℝ) * k^2) * h1 + ((6757/97468 : ℝ) + (-5112/24367 : ℝ) * k^1 + (4293/24367 : ℝ) * k^2) * h2 + ((74327/97468 : ℝ) + (-56232/24367 : ℝ) * k^1 + (47223/24367 : ℝ) * k^2) * h3 + ((-6757/97468 : ℝ) + (5112/24367 : ℝ) * k^1 + (-4293/24367 : ℝ) * k^2) * h4 + ((6757/48734 : ℝ) + (-10224/24367 : ℝ) * k^1 + (8586/24367 : ℝ) * k^2) * h5 + ((-6757/48734 : ℝ) + (10224/24367 : ℝ) * k^1 + (-8586/24367 : ℝ) * k^2) * h6

theorem constraints (k : ℝ) :
    (∃ w0 w1 w2 w3 w4 : ℝ, observations k w0 w1 w2 w3 w4) ↔ ((1 : ℝ)) = 0 := by
  constructor
  · rintro ⟨w0, w1, w2, w3, w4,h⟩
    exact forces _ w0 w1 w2 w3 w4 h
  · intro hk
    refine ⟨(0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ?_⟩
    unfold observations
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination ((-1 : ℝ)) * hk
    · linear_combination ((-16 : ℝ) + (80 : ℝ) * k^1 + (-128 : ℝ) * k^2 + (64 : ℝ) * k^3) * hk
    · linear_combination ((-400 : ℝ) + (2160 : ℝ) * k^1 + (-3456 : ℝ) * k^2 + (1728 : ℝ) * k^3) * hk
    · linear_combination ((-217 : ℝ) + (920 : ℝ) * k^1 + (-1216 : ℝ) * k^2 + (512 : ℝ) * k^3) * hk
    · linear_combination ((-729 : ℝ) + (2916 : ℝ) * k^1 + (-3888 : ℝ) * k^2 + (1728 : ℝ) * k^3) * hk
    · linear_combination ((-144 : ℝ) + (672 : ℝ) * k^1 + (-1024 : ℝ) * k^2 + (512 : ℝ) * k^3) * hk
    · linear_combination ((-245 : ℝ) + (952 : ℝ) * k^1 + (-1216 : ℝ) * k^2 + (512 : ℝ) * k^3) * hk
    · linear_combination ((-1417 : ℝ) + (6320 : ℝ) * k^1 + (-8960 : ℝ) * k^2 + (4096 : ℝ) * k^3) * hk

theorem pivots (k w0 w1 w2 w3 w4 : ℝ) (h : observations k w0 w1 w2 w3 w4) :
    (1 : ℝ) * w0 = (0 : ℝ) ∧
    (1 : ℝ) * w1 = (0 : ℝ) ∧
    (1 : ℝ) * w2 = (0 : ℝ) ∧
    (1 : ℝ) * w3 = (0 : ℝ) ∧
    (1 : ℝ) * w4 = (0 : ℝ) := by
  have hk := forces _ w0 w1 w2 w3 w4 h
  unfold observations at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (1 : ℝ) * h0 + ((1 : ℝ)) * hk
  · linear_combination (-1/32 : ℝ) * h2 + (9/16 : ℝ) * h5 + ((137/2 : ℝ) + (-621/2 : ℝ) * k^1 + (468 : ℝ) * k^2 + (-234 : ℝ) * k^3) * hk
  · linear_combination (-4 : ℝ) * h0 + (1/2 : ℝ) * h2 + (9/2 : ℝ) * h3 + (-1/2 : ℝ) * h4 + ((808 : ℝ) + (-3762 : ℝ) * k^1 + (5256 : ℝ) * k^2 + (-2304 : ℝ) * k^3) * hk
  · linear_combination (1/32 : ℝ) * h2 + (-1/16 : ℝ) * h5 + ((7/2 : ℝ) + (-51/2 : ℝ) * k^1 + (44 : ℝ) * k^2 + (-22 : ℝ) * k^3) * hk
  · linear_combination (-3/8 : ℝ) * h0 + (3/8 : ℝ) * h3 + ((81 : ℝ) + (-345 : ℝ) * k^1 + (456 : ℝ) * k^2 + (-192 : ℝ) * k^3) * hk


end Generated

#print axioms Generated.constraints
#print axioms Generated.pivots
