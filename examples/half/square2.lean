import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Generated
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

def observations (k w0 w1 w2 : ℝ) : Prop :=
    (1 : ℝ) * w0 = ((1 : ℝ)) ∧
    (0 : ℝ) = ((16 : ℝ) + (-80 : ℝ) * k^1 + (128 : ℝ) * k^2 + (-64 : ℝ) * k^3) ∧
    (4 : ℝ) * w0 + (36 : ℝ) * w1 = ((400 : ℝ) + (-2160 : ℝ) * k^1 + (3456 : ℝ) * k^2 + (-1728 : ℝ) * k^3) ∧
    (1 : ℝ) * w0 + (8/3 : ℝ) * w2 = ((217 : ℝ) + (-920 : ℝ) * k^1 + (1216 : ℝ) * k^2 + (-512 : ℝ) * k^3) ∧
    (9 : ℝ) * w0 + (36 : ℝ) * w1 + (24 : ℝ) * w2 = ((449 : ℝ) + (-2628 : ℝ) * k^1 + (3888 : ℝ) * k^2 + (-1728 : ℝ) * k^3) ∧
    (2 : ℝ) * w0 + (2 : ℝ) * w1 = ((144 : ℝ) + (-672 : ℝ) * k^1 + (1024 : ℝ) * k^2 + (-512 : ℝ) * k^3) ∧
    (1 : ℝ) * w0 + (2 : ℝ) * w1 + (8/3 : ℝ) * w2 = ((217 : ℝ) + (-920 : ℝ) * k^1 + (1216 : ℝ) * k^2 + (-512 : ℝ) * k^3) ∧
    (10 : ℝ) * w0 + (1 : ℝ) * w1 + (32/3 : ℝ) * w2 = ((1425 : ℝ) + (-6320 : ℝ) * k^1 + (8960 : ℝ) * k^2 + (-4096 : ℝ) * k^3)

theorem forces (k w0 w1 w2 : ℝ) (h : observations k w0 w1 w2) : ((1 : ℝ)) = 0 := by
  unfold observations at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  linear_combination ((-2041/1058 : ℝ) + (3510/529 : ℝ) * k^1 + (-2754/529 : ℝ) * k^2) * h0 + ((-970533/16928 : ℝ) + (616977/4232 : ℝ) * k^1 + (-49572/529 : ℝ) * k^2) * h1 + ((2041/4232 : ℝ) + (-1755/1058 : ℝ) * k^1 + (1377/1058 : ℝ) * k^2) * h2 + ((18369/4232 : ℝ) + (-15795/1058 : ℝ) * k^1 + (12393/1058 : ℝ) * k^2) * h3 + ((-2041/4232 : ℝ) + (1755/1058 : ℝ) * k^1 + (-1377/1058 : ℝ) * k^2) * h4

theorem constraints (k : ℝ) :
    (∃ w0 w1 w2 : ℝ, observations k w0 w1 w2) ↔ ((1 : ℝ)) = 0 := by
  constructor
  · rintro ⟨w0, w1, w2,h⟩
    exact forces _ w0 w1 w2 h
  · intro hk
    refine ⟨(0 : ℝ), (0 : ℝ), (0 : ℝ), ?_⟩
    unfold observations
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination ((-1 : ℝ)) * hk
    · linear_combination ((-16 : ℝ) + (80 : ℝ) * k^1 + (-128 : ℝ) * k^2 + (64 : ℝ) * k^3) * hk
    · linear_combination ((-400 : ℝ) + (2160 : ℝ) * k^1 + (-3456 : ℝ) * k^2 + (1728 : ℝ) * k^3) * hk
    · linear_combination ((-217 : ℝ) + (920 : ℝ) * k^1 + (-1216 : ℝ) * k^2 + (512 : ℝ) * k^3) * hk
    · linear_combination ((-449 : ℝ) + (2628 : ℝ) * k^1 + (-3888 : ℝ) * k^2 + (1728 : ℝ) * k^3) * hk
    · linear_combination ((-144 : ℝ) + (672 : ℝ) * k^1 + (-1024 : ℝ) * k^2 + (512 : ℝ) * k^3) * hk
    · linear_combination ((-217 : ℝ) + (920 : ℝ) * k^1 + (-1216 : ℝ) * k^2 + (512 : ℝ) * k^3) * hk
    · linear_combination ((-1425 : ℝ) + (6320 : ℝ) * k^1 + (-8960 : ℝ) * k^2 + (4096 : ℝ) * k^3) * hk

theorem pivots (k w0 w1 w2 : ℝ) (h : observations k w0 w1 w2) :
    (1 : ℝ) * w0 = (0 : ℝ) ∧
    (1 : ℝ) * w1 = (0 : ℝ) ∧
    (1 : ℝ) * w2 = (0 : ℝ) := by
  have hk := forces _ w0 w1 w2 h
  unfold observations at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (1 : ℝ) * h0 + ((1 : ℝ)) * hk
  · linear_combination (-1/9 : ℝ) * h0 + (1/36 : ℝ) * h2 + ((11 : ℝ) + (-60 : ℝ) * k^1 + (96 : ℝ) * k^2 + (-48 : ℝ) * k^3) * hk
  · linear_combination (-3/8 : ℝ) * h0 + (3/8 : ℝ) * h3 + ((81 : ℝ) + (-345 : ℝ) * k^1 + (456 : ℝ) * k^2 + (-192 : ℝ) * k^3) * hk


end Generated

#print axioms Generated.constraints
#print axioms Generated.pivots
