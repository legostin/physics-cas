import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Generated
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

def observations (k w0 w1 w2 w3 w4 w5 w6 w7 w8 : ℝ) : Prop :=
    (1 : ℝ) * w0 = ((1 : ℝ)) ∧
    (8 : ℝ) * w5 + (16/3 : ℝ) * w6 = ((16 : ℝ) + (-80 : ℝ) * k^1 + (128 : ℝ) * k^2 + (-64 : ℝ) * k^3) ∧
    (4 : ℝ) * w1 + (36 : ℝ) * w3 + (216 : ℝ) * w5 + (144 : ℝ) * w6 = ((400 : ℝ) + (-2160 : ℝ) * k^1 + (3456 : ℝ) * k^2 + (-1728 : ℝ) * k^3) ∧
    (1 : ℝ) * w0 + (8/3 : ℝ) * w4 + (64 : ℝ) * w5 + (32/3 : ℝ) * w6 + (16 : ℝ) * w7 + (4 : ℝ) * w8 = ((217 : ℝ) + (-920 : ℝ) * k^1 + (1216 : ℝ) * k^2 + (-512 : ℝ) * k^3) ∧
    (1 : ℝ) * w0 + (4 : ℝ) * w1 + (-2 : ℝ) * w2 + (36 : ℝ) * w3 + (24 : ℝ) * w4 + (216 : ℝ) * w5 + (144 : ℝ) * w6 + (36 : ℝ) * w7 + (6 : ℝ) * w8 = ((531 : ℝ) + (-2700 : ℝ) * k^1 + (3888 : ℝ) * k^2 + (-1728 : ℝ) * k^3) ∧
    (2 : ℝ) * w1 + (2 : ℝ) * w3 + (64 : ℝ) * w5 + (32/3 : ℝ) * w6 = ((144 : ℝ) + (-672 : ℝ) * k^1 + (1024 : ℝ) * k^2 + (-512 : ℝ) * k^3) ∧
    (1 : ℝ) * w0 + (2 : ℝ) * w1 + (1 : ℝ) * w2 + (2 : ℝ) * w3 + (8/3 : ℝ) * w4 + (64 : ℝ) * w5 + (32/3 : ℝ) * w6 + (16 : ℝ) * w7 + (4 : ℝ) * w8 = ((215 : ℝ) + (-920 : ℝ) * k^1 + (1216 : ℝ) * k^2 + (-512 : ℝ) * k^3) ∧
    (1 : ℝ) * w0 + (9 : ℝ) * w1 + (1 : ℝ) * w3 + (32/3 : ℝ) * w4 + (512 : ℝ) * w5 + (256/3 : ℝ) * w6 + (64 : ℝ) * w7 + (8 : ℝ) * w8 = ((1425 : ℝ) + (-6320 : ℝ) * k^1 + (8960 : ℝ) * k^2 + (-4096 : ℝ) * k^3) ∧
    (8 : ℝ) * w0 + (17 : ℝ) * w1 + (10 : ℝ) * w2 + (137 : ℝ) * w3 + (128 : ℝ) * w4 + (1728 : ℝ) * w5 + (768 : ℝ) * w6 + (288 : ℝ) * w7 + (48 : ℝ) * w8 = ((4620 : ℝ) + (-21984 : ℝ) * k^1 + (31104 : ℝ) * k^2 + (-13824 : ℝ) * k^3) ∧
    (8 : ℝ) * w0 + (1 : ℝ) * w1 + (-2 : ℝ) * w2 + (49 : ℝ) * w3 + (208/3 : ℝ) * w4 + (512 : ℝ) * w5 + (832/3 : ℝ) * w6 + (128 : ℝ) * w7 + (32 : ℝ) * w8 = ((1524 : ℝ) + (-7168 : ℝ) * k^1 + (9728 : ℝ) * k^2 + (-4096 : ℝ) * k^3) ∧
    (5 : ℝ) * w1 + (13 : ℝ) * w3 + (512 : ℝ) * w5 + (448/3 : ℝ) * w6 = ((1112 : ℝ) + (-5312 : ℝ) * k^1 + (8192 : ℝ) * k^2 + (-4096 : ℝ) * k^3) ∧
    (125 : ℝ) * w0 + (8 : ℝ) * w1 + (-18 : ℝ) * w2 + (8 : ℝ) * w3 + (240 : ℝ) * w4 + (1728 : ℝ) * w5 + (576 : ℝ) * w6 + (720 : ℝ) * w7 + (300 : ℝ) * w8 = ((7325 : ℝ) + (-29736 : ℝ) * k^1 + (36288 : ℝ) * k^2 + (-13824 : ℝ) * k^3)

theorem forces (k w0 w1 w2 w3 w4 w5 w6 w7 w8 : ℝ) (h : observations k w0 w1 w2 w3 w4 w5 w6 w7 w8) : (0 : ℝ) = 0 := by
  unfold observations at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  ring

theorem constraints (k : ℝ) :
    (∃ w0 w1 w2 w3 w4 w5 w6 w7 w8 : ℝ, observations k w0 w1 w2 w3 w4 w5 w6 w7 w8) ↔ (0 : ℝ) = 0 := by
  constructor
  · rintro ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8,h⟩
    exact forces _ w0 w1 w2 w3 w4 w5 w6 w7 w8 h
  · intro hk
    refine ⟨((1 : ℝ)), ((1 : ℝ)), ((-2 : ℝ)), ((-1 : ℝ)), ((-3/2 : ℝ)), ((7/3 : ℝ) + (-32/3 : ℝ) * k^1 + (16 : ℝ) * k^2 + (-8 : ℝ) * k^3), ((-1/2 : ℝ) + (1 : ℝ) * k^1), ((4 : ℝ) + (-14 : ℝ) * k^1 + (12 : ℝ) * k^2), ((3 : ℝ) + (-6 : ℝ) * k^1), ?_⟩
    unfold observations
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring

theorem pivots (k w0 w1 w2 w3 w4 w5 w6 w7 w8 : ℝ) (h : observations k w0 w1 w2 w3 w4 w5 w6 w7 w8) :
    (1 : ℝ) * w0 = ((1 : ℝ)) ∧
    (1 : ℝ) * w1 = ((1 : ℝ)) ∧
    (1 : ℝ) * w2 = ((-2 : ℝ)) ∧
    (1 : ℝ) * w3 = ((-1 : ℝ)) ∧
    (1 : ℝ) * w4 = ((-3/2 : ℝ)) ∧
    (1 : ℝ) * w5 = ((7/3 : ℝ) + (-32/3 : ℝ) * k^1 + (16 : ℝ) * k^2 + (-8 : ℝ) * k^3) ∧
    (1 : ℝ) * w6 = ((-1/2 : ℝ) + (1 : ℝ) * k^1) ∧
    (1 : ℝ) * w7 = ((4 : ℝ) + (-14 : ℝ) * k^1 + (12 : ℝ) * k^2) ∧
    (1 : ℝ) * w8 = ((3 : ℝ) + (-6 : ℝ) * k^1) := by
  have hk := forces _ w0 w1 w2 w3 w4 w5 w6 w7 w8 h
  unfold observations at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (1 : ℝ) * h0
  · linear_combination (-9/836 : ℝ) * h0 + (14445/13376 : ℝ) * h1 + (-535/13376 : ℝ) * h2 + (-657/1672 : ℝ) * h3 + (45/418 : ℝ) * h4 + (-27/836 : ℝ) * h5 + (765/1672 : ℝ) * h6 + (27/836 : ℝ) * h7 + (-81/3344 : ℝ) * h8
  · linear_combination (4/209 : ℝ) * h0 + (-351/836 : ℝ) * h1 + (13/836 : ℝ) * h2 + (-63/209 : ℝ) * h3 + (-40/209 : ℝ) * h4 + (12/209 : ℝ) * h5 + (39/209 : ℝ) * h6 + (-12/209 : ℝ) * h7 + (9/209 : ℝ) * h8
  · linear_combination (1/836 : ℝ) * h0 + (-11637/13376 : ℝ) * h1 + (431/13376 : ℝ) * h2 + (73/1672 : ℝ) * h3 + (-5/418 : ℝ) * h4 + (3/836 : ℝ) * h5 + (-85/1672 : ℝ) * h6 + (-3/836 : ℝ) * h7 + (9/3344 : ℝ) * h8
  · linear_combination (37/3344 : ℝ) * h0 + (21/418 : ℝ) * h1 + (-12/209 : ℝ) * h2 + (-1/418 : ℝ) * h3 + (3/209 : ℝ) * h4 + (369/1672 : ℝ) * h5 + (-107/1672 : ℝ) * h6 + (-111/3344 : ℝ) * h7 + (31/3344 : ℝ) * h8
  · linear_combination (1/2508 : ℝ) * h0 + (-2023/40128 : ℝ) * h1 + (13/40128 : ℝ) * h2 + (73/5016 : ℝ) * h3 + (-5/1254 : ℝ) * h4 + (221/10032 : ℝ) * h5 + (-85/5016 : ℝ) * h6 + (-1/836 : ℝ) * h7 + (3/3344 : ℝ) * h8
  · linear_combination (-1/1672 : ℝ) * h0 + (7039/26752 : ℝ) * h1 + (-13/26752 : ℝ) * h2 + (-73/3344 : ℝ) * h3 + (5/836 : ℝ) * h4 + (-221/6688 : ℝ) * h5 + (85/3344 : ℝ) * h6 + (3/1672 : ℝ) * h7 + (-9/6688 : ℝ) * h8
  · linear_combination (289/10032 : ℝ) * h0 + (-1379/6688 : ℝ) * h1 + (113/6688 : ℝ) * h2 + (-421/5016 : ℝ) * h3 + (3/836 : ℝ) * h4 + (-189/836 : ℝ) * h5 + (181/5016 : ℝ) * h6 + (129/3344 : ℝ) * h7 + (-29/10032 : ℝ) * h8
  · linear_combination (-631/1672 : ℝ) * h0 + (2997/3344 : ℝ) * h1 + (-111/3344 : ℝ) * h2 + (345/836 : ℝ) * h3 + (5/209 : ℝ) * h4 + (103/209 : ℝ) * h5 + (85/836 : ℝ) * h6 + (-197/1672 : ℝ) * h7 + (-9/1672 : ℝ) * h8


noncomputable def support (w0 w1 w2 w3 w4 w5 w6 w7 w8 : ℝ) : ℕ :=
    (if w0 = 0 then (0 : ℕ) else 1) +
    (if w1 = 0 then (0 : ℕ) else 1) +
    (if w2 = 0 then (0 : ℕ) else 1) +
    (if w3 = 0 then (0 : ℕ) else 1) +
    (if w4 = 0 then (0 : ℕ) else 1) +
    (if w5 = 0 then (0 : ℕ) else 1) +
    (if w6 = 0 then (0 : ℕ) else 1) +
    (if w7 = 0 then (0 : ℕ) else 1) +
    (if w8 = 0 then (0 : ℕ) else 1)

theorem sparsest (k w0 w1 w2 w3 w4 w5 w6 w7 w8 : ℝ) (h : observations k w0 w1 w2 w3 w4 w5 w6 w7 w8) :
    5 ≤ support w0 w1 w2 w3 w4 w5 w6 w7 w8 ∧ (support w0 w1 w2 w3 w4 w5 w6 w7 w8 = 5 ↔ k = (1/2 : ℝ)) := by
  have eqs := pivots k w0 w1 w2 w3 w4 w5 w6 w7 w8 h
  rcases eqs with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
  rw [one_mul] at a0
  rw [one_mul] at a1
  rw [one_mul] at a2
  rw [one_mul] at a3
  rw [one_mul] at a4
  rw [one_mul] at a5
  rw [one_mul] at a6
  rw [one_mul] at a7
  rw [one_mul] at a8
  unfold support
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8]
  by_cases hk : k = (1/2 : ℝ)
  · subst k
    norm_num
  have neq : ((-1/2 : ℝ) + (1 : ℝ) * k^1) ≠ 0 := by
    intro eq
    apply hk
    linear_combination (1 : ℝ) * eq
  have score1 : (if ((1 : ℝ))=0 then (0:ℕ) else 1)=1 := by norm_num
  have score2 : (if ((-2 : ℝ))=0 then (0:ℕ) else 1)=1 := by norm_num
  have score3 : (if ((-1 : ℝ))=0 then (0:ℕ) else 1)=1 := by norm_num
  have score4 : (if ((-3/2 : ℝ))=0 then (0:ℕ) else 1)=1 := by norm_num
  simp only [neq, ↓reduceIte, hk, iff_false, score1, score2, score3, score4]
  omega

#print axioms Generated.sparsest

end Generated

#print axioms Generated.constraints
#print axioms Generated.pivots
