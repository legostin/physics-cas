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
    (9 : ℝ) * w0 + (36 : ℝ) * w1 + (24 : ℝ) * w2 = ((729 : ℝ) + (-2916 : ℝ) * k^1 + (3888 : ℝ) * k^2 + (-1728 : ℝ) * k^3) ∧
    (2 : ℝ) * w0 + (2 : ℝ) * w1 = ((144 : ℝ) + (-672 : ℝ) * k^1 + (1024 : ℝ) * k^2 + (-512 : ℝ) * k^3) ∧
    (1 : ℝ) * w0 + (2 : ℝ) * w1 + (8/3 : ℝ) * w2 = ((245 : ℝ) + (-952 : ℝ) * k^1 + (1216 : ℝ) * k^2 + (-512 : ℝ) * k^3) ∧
    (10 : ℝ) * w0 + (1 : ℝ) * w1 + (32/3 : ℝ) * w2 = ((1417 : ℝ) + (-6320 : ℝ) * k^1 + (8960 : ℝ) * k^2 + (-4096 : ℝ) * k^3)

theorem forces (k w0 w1 w2 : ℝ) (h : observations k w0 w1 w2) : ((1 : ℝ)) = 0 := by
  unfold observations at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  linear_combination ((-49/50 : ℝ) + (904/225 : ℝ) * k^1 + (-1534/225 : ℝ) * k^2 + (104/25 : ℝ) * k^3) * h0 + ((-901/40 : ℝ) + (4669/50 : ℝ) * k^1 + (-7189/50 : ℝ) * k^2 + (1872/25 : ℝ) * k^3) * h1 + ((171/800 : ℝ) + (-226/225 : ℝ) * k^1 + (767/450 : ℝ) * k^2 + (-26/25 : ℝ) * k^3) * h2 + ((391/200 : ℝ) + (-226/25 : ℝ) * k^1 + (767/50 : ℝ) * k^2 + (-234/25 : ℝ) * k^3) * h3 + ((-391/1800 : ℝ) + (226/225 : ℝ) * k^1 + (-767/450 : ℝ) * k^2 + (26/25 : ℝ) * k^3) * h4 + ((1/16 : ℝ)) * h5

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
    · linear_combination ((-729 : ℝ) + (2916 : ℝ) * k^1 + (-3888 : ℝ) * k^2 + (1728 : ℝ) * k^3) * hk
    · linear_combination ((-144 : ℝ) + (672 : ℝ) * k^1 + (-1024 : ℝ) * k^2 + (512 : ℝ) * k^3) * hk
    · linear_combination ((-245 : ℝ) + (952 : ℝ) * k^1 + (-1216 : ℝ) * k^2 + (512 : ℝ) * k^3) * hk
    · linear_combination ((-1417 : ℝ) + (6320 : ℝ) * k^1 + (-8960 : ℝ) * k^2 + (4096 : ℝ) * k^3) * hk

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
