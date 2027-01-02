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
    (1 : ℝ) * w0 + (4 : ℝ) * w1 + (-2 : ℝ) * w2 + (36 : ℝ) * w3 + (24 : ℝ) * w4 = ((531 : ℝ) + (-2700 : ℝ) * k^1 + (3888 : ℝ) * k^2 + (-1728 : ℝ) * k^3) ∧
    (2 : ℝ) * w1 + (2 : ℝ) * w3 = ((144 : ℝ) + (-672 : ℝ) * k^1 + (1024 : ℝ) * k^2 + (-512 : ℝ) * k^3) ∧
    (1 : ℝ) * w0 + (2 : ℝ) * w1 + (1 : ℝ) * w2 + (2 : ℝ) * w3 + (8/3 : ℝ) * w4 = ((215 : ℝ) + (-920 : ℝ) * k^1 + (1216 : ℝ) * k^2 + (-512 : ℝ) * k^3) ∧
    (1 : ℝ) * w0 + (9 : ℝ) * w1 + (1 : ℝ) * w3 + (32/3 : ℝ) * w4 = ((1425 : ℝ) + (-6320 : ℝ) * k^1 + (8960 : ℝ) * k^2 + (-4096 : ℝ) * k^3)

theorem forces (k w0 w1 w2 w3 w4 : ℝ) (h : observations k w0 w1 w2 w3 w4) : ((-1/2 : ℝ) + (1 : ℝ) * k^1) = 0 := by
  unfold observations at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  linear_combination ((274/4675 : ℝ) + (-648/4675 : ℝ) * k^1) * h0 + ((18617/18700 : ℝ) + (-648/425 : ℝ) * k^1) * h1 + ((-137/18700 : ℝ) + (81/4675 : ℝ) * k^1) * h2 + ((-137/1700 : ℝ) + (81/425 : ℝ) * k^1) * h3 + ((137/18700 : ℝ) + (-81/4675 : ℝ) * k^1) * h4 + ((-137/9350 : ℝ) + (162/4675 : ℝ) * k^1) * h5 + ((137/9350 : ℝ) + (-162/4675 : ℝ) * k^1) * h6

theorem constraints (k : ℝ) :
    (∃ w0 w1 w2 w3 w4 : ℝ, observations k w0 w1 w2 w3 w4) ↔ ((-1/2 : ℝ) + (1 : ℝ) * k^1) = 0 := by
  constructor
  · rintro ⟨w0, w1, w2, w3, w4,h⟩
    exact forces _ w0 w1 w2 w3 w4 h
  · intro hk
    refine ⟨((1 : ℝ)), ((1 : ℝ)), ((-2 : ℝ)), ((-1 : ℝ)), ((-3/2 : ℝ)), ?_⟩
    unfold observations
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ring
    · linear_combination ((32 : ℝ) + (-96 : ℝ) * k^1 + (64 : ℝ) * k^2) * hk
    · linear_combination ((864 : ℝ) + (-2592 : ℝ) * k^1 + (1728 : ℝ) * k^2) * hk
    · linear_combination ((440 : ℝ) + (-960 : ℝ) * k^1 + (512 : ℝ) * k^2) * hk
    · linear_combination ((1188 : ℝ) + (-3024 : ℝ) * k^1 + (1728 : ℝ) * k^2) * hk
    · linear_combination ((288 : ℝ) + (-768 : ℝ) * k^1 + (512 : ℝ) * k^2) * hk
    · linear_combination ((440 : ℝ) + (-960 : ℝ) * k^1 + (512 : ℝ) * k^2) * hk
    · linear_combination ((2864 : ℝ) + (-6912 : ℝ) * k^1 + (4096 : ℝ) * k^2) * hk

theorem pivots (k w0 w1 w2 w3 w4 : ℝ) (h : observations k w0 w1 w2 w3 w4) :
    (1 : ℝ) * w0 = ((1 : ℝ)) ∧
    (1 : ℝ) * w1 = ((1 : ℝ)) ∧
    (1 : ℝ) * w2 = ((-2 : ℝ)) ∧
    (1 : ℝ) * w3 = ((-1 : ℝ)) ∧
    (1 : ℝ) * w4 = ((-3/2 : ℝ)) := by
  have hk := forces _ w0 w1 w2 w3 w4 h
  unfold observations at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (1 : ℝ) * h0
  · linear_combination (-1/32 : ℝ) * h2 + (9/16 : ℝ) * h5 + ((-135 : ℝ) + (351 : ℝ) * k^1 + (-234 : ℝ) * k^2) * hk
  · linear_combination (-4 : ℝ) * h0 + (1/2 : ℝ) * h2 + (9/2 : ℝ) * h3 + (-1/2 : ℝ) * h4 + ((-1818 : ℝ) + (4104 : ℝ) * k^1 + (-2304 : ℝ) * k^2) * hk
  · linear_combination (1/32 : ℝ) * h2 + (-1/16 : ℝ) * h5 + ((-9 : ℝ) + (33 : ℝ) * k^1 + (-22 : ℝ) * k^2) * hk
  · linear_combination (-3/8 : ℝ) * h0 + (3/8 : ℝ) * h3 + ((-165 : ℝ) + (360 : ℝ) * k^1 + (-192 : ℝ) * k^2) * hk


end Generated

#print axioms Generated.constraints
#print axioms Generated.pivots
