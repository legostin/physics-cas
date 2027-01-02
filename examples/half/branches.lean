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
    (1 : ℝ) * w0 + (2 : ℝ) * w1 = ((7 : ℝ))

theorem forces (k w0 w1 : ℝ) (h : observations k w0 w1) : ((-4 : ℝ) + (1 : ℝ) * k^2) = 0 := by
  unfold observations at h
  rcases h with ⟨h0, h1, h2⟩
  linear_combination ((1/2 : ℝ)) * h0 + ((-1 : ℝ)) * h1 + ((1/2 : ℝ)) * h2

theorem constraints (k : ℝ) :
    (∃ w0 w1 : ℝ, observations k w0 w1) ↔ ((-4 : ℝ) + (1 : ℝ) * k^2) = 0 := by
  constructor
  · rintro ⟨w0, w1,h⟩
    exact forces _ w0 w1 h
  · intro hk
    refine ⟨((1 : ℝ)), ((3 : ℝ)), ?_⟩
    unfold observations
    refine ⟨?_, ?_, ?_⟩
    · ring
    · linear_combination ((-1 : ℝ)) * hk
    · ring

theorem pivots (k w0 w1 : ℝ) (h : observations k w0 w1) :
    (1 : ℝ) * w0 = ((1 : ℝ)) ∧
    (1 : ℝ) * w1 = ((3 : ℝ)) := by
  have hk := forces _ w0 w1 h
  unfold observations at h
  rcases h with ⟨h0, h1, h2⟩
  refine ⟨?_, ?_⟩
  · linear_combination (1 : ℝ) * h0
  · linear_combination (-1 : ℝ) * h0 + (1 : ℝ) * h1 + ((1 : ℝ)) * hk


end Generated

#print axioms Generated.constraints
#print axioms Generated.pivots
