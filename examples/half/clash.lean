import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Generated
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

def observations (k w0 w1 : ℝ) : Prop :=
    (1 : ℝ) * w0 = ((1 : ℝ)) ∧
    (1 : ℝ) * w0 + (1 : ℝ) * w1 = ((1 : ℝ) * k^2) ∧
    (1 : ℝ) * w0 + (2 : ℝ) * w1 = ((7 : ℝ)) ∧
    (1 : ℝ) * w0 + (3 : ℝ) * w1 = ((8 : ℝ) + (1 : ℝ) * k^1) ∧
    (1 : ℝ) * w0 + (4 : ℝ) * w1 = ((14 : ℝ))

theorem forces (k w0 w1 : ℝ) (h : observations k w0 w1) : ((1 : ℝ)) = 0 := by
  unfold observations at h
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  linear_combination ((-7 : ℝ) + (-2 : ℝ) * k^1) * h0 + ((4 : ℝ)) * h1 + ((12 : ℝ) + (6 : ℝ) * k^1) * h2 + ((-8 : ℝ) + (-4 : ℝ) * k^1) * h3 + ((-1 : ℝ)) * h4

theorem constraints (k : ℝ) :
    (∃ w0 w1 : ℝ, observations k w0 w1) ↔ ((1 : ℝ)) = 0 := by
  constructor
  · rintro ⟨w0, w1,h⟩
    exact forces _ w0 w1 h
  · intro hk
    refine ⟨(0 : ℝ), (0 : ℝ), ?_⟩
    unfold observations
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · linear_combination ((-1 : ℝ)) * hk
    · linear_combination ((-1 : ℝ) * k^2) * hk
    · linear_combination ((-7 : ℝ)) * hk
    · linear_combination ((-8 : ℝ) + (-1 : ℝ) * k^1) * hk
    · linear_combination ((-14 : ℝ)) * hk

theorem pivots (k w0 w1 : ℝ) (h : observations k w0 w1) :
    (1 : ℝ) * w0 = (0 : ℝ) ∧
    (1 : ℝ) * w1 = (0 : ℝ) := by
  have hk := forces _ w0 w1 h
  unfold observations at h
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  refine ⟨?_, ?_⟩
  · linear_combination (1 : ℝ) * h0 + ((1 : ℝ)) * hk
  · linear_combination (-1 : ℝ) * h0 + (1 : ℝ) * h1 + ((-1 : ℝ) + (1 : ℝ) * k^2) * hk


end Generated

#print axioms Generated.constraints
#print axioms Generated.pivots
