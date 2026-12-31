-- Exact conditional optimum if present. Failed allocations apply only to the sampled weights.
import PhysicsCAS.Tradeoff

noncomputable section
namespace Generated
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

def rawN (x0 x1 x2 x3 : ℝ) := (27 : ℝ) * x0 * x1 * x2

def rawD (x0 x1 x2 x3 : ℝ) := (1 : ℝ) * x0^3 +
    (3 : ℝ) * x0^2 * x1 +
    (3 : ℝ) * x0^2 * x2 +
    (3 : ℝ) * x0^2 * x3 +
    (3 : ℝ) * x0 * x1^2 +
    (6 : ℝ) * x0 * x1 * x2 +
    (6 : ℝ) * x0 * x1 * x3 +
    (3 : ℝ) * x0 * x2^2 +
    (6 : ℝ) * x0 * x2 * x3 +
    (3 : ℝ) * x0 * x3^2 +
    (1 : ℝ) * x1^3 +
    (3 : ℝ) * x1^2 * x2 +
    (3 : ℝ) * x1^2 * x3 +
    (3 : ℝ) * x1 * x2^2 +
    (6 : ℝ) * x1 * x2 * x3 +
    (3 : ℝ) * x1 * x3^2 +
    (1 : ℝ) * x2^3 +
    (3 : ℝ) * x2^2 * x3 +
    (3 : ℝ) * x2 * x3^2 +
    (1 : ℝ) * x3^3

def fDen (x0 x1 x2 x3 : ℝ) :=
    (1 : ℝ) * x0^3 +
    (3 : ℝ) * x0^2 * x1 +
    (3 : ℝ) * x0^2 * x2 +
    (3 : ℝ) * x0^2 * x3 +
    (3 : ℝ) * x0 * x1^2 +
    (6 : ℝ) * x0 * x1 * x2 +
    (6 : ℝ) * x0 * x1 * x3 +
    (3 : ℝ) * x0 * x2^2 +
    (6 : ℝ) * x0 * x2 * x3 +
    (3 : ℝ) * x0 * x3^2 +
    (1 : ℝ) * x1^3 +
    (3 : ℝ) * x1^2 * x2 +
    (3 : ℝ) * x1^2 * x3 +
    (3 : ℝ) * x1 * x2^2 +
    (6 : ℝ) * x1 * x2 * x3 +
    (3 : ℝ) * x1 * x3^2 +
    (1 : ℝ) * x2^3 +
    (3 : ℝ) * x2^2 * x3 +
    (3 : ℝ) * x2 * x3^2 +
    (1 : ℝ) * x3^3

theorem proofDen (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (hn : 0 < x0+x1+x2+x3) :
    0 < fDen x0 x1 x2 x3 := by
  unfold fDen
  have nz : 0 < x0 ∨ 0 < x1 ∨ 0 < x2 ∨ 0 < x3 := by
    by_contra! h
    linarith
  have hp : 0 < (1 : ℝ) * x0^3 +
    (1 : ℝ) * x1^3 +
    (1 : ℝ) * x2^3 +
    (1 : ℝ) * x3^3 := by
    rcases nz with h | h | h | h <;> positivity
  have hq : 0 ≤ (3 : ℝ) * x0^2 * x1 +
    (3 : ℝ) * x0^2 * x2 +
    (3 : ℝ) * x0^2 * x3 +
    (3 : ℝ) * x0 * x1^2 +
    (6 : ℝ) * x0 * x1 * x2 +
    (6 : ℝ) * x0 * x1 * x3 +
    (3 : ℝ) * x0 * x2^2 +
    (6 : ℝ) * x0 * x2 * x3 +
    (3 : ℝ) * x0 * x3^2 +
    (3 : ℝ) * x1^2 * x2 +
    (3 : ℝ) * x1^2 * x3 +
    (3 : ℝ) * x1 * x2^2 +
    (6 : ℝ) * x1 * x2 * x3 +
    (3 : ℝ) * x1 * x3^2 +
    (3 : ℝ) * x2^2 * x3 +
    (3 : ℝ) * x2 * x3^2 := by positivity
  convert add_pos_of_pos_of_nonneg hp hq using 1
  ring

theorem den : ∀ x0 x1 x2 x3 : ℝ, 0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → 0 < x0+x1+x2+x3 → 0 < rawD x0 x1 x2 x3 := by
  exact proofDen

theorem excluded0 : rawN (3 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) / rawD (3 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded1 : rawN (0 : ℝ) (3 : ℝ) (0 : ℝ) (1 : ℝ) / rawD (0 : ℝ) (3 : ℝ) (0 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded2 : rawN (0 : ℝ) (0 : ℝ) (3 : ℝ) (1 : ℝ) / rawD (0 : ℝ) (0 : ℝ) (3 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded3 : rawN (3/2 : ℝ) (3/2 : ℝ) (0 : ℝ) (1 : ℝ) / rawD (3/2 : ℝ) (3/2 : ℝ) (0 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded4 : rawN (3/2 : ℝ) (0 : ℝ) (3/2 : ℝ) (1 : ℝ) / rawD (3/2 : ℝ) (0 : ℝ) (3/2 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded5 : rawN (0 : ℝ) (3/2 : ℝ) (3/2 : ℝ) (1 : ℝ) / rawD (0 : ℝ) (3/2 : ℝ) (3/2 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded6 : rawN (2 : ℝ) (1 : ℝ) (0 : ℝ) (1 : ℝ) / rawD (2 : ℝ) (1 : ℝ) (0 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded7 : rawN (2 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (2 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded8 : rawN (1 : ℝ) (2 : ℝ) (0 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (2 : ℝ) (0 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) := by
  norm_num [rawN,rawD]

def secN (x0 x1 : ℝ) := (1 : ℝ) * x0^3

def secD (x0 x1 : ℝ) := (1 : ℝ) * x0^3 +
    (3 : ℝ) * x0^2 * x1 +
    (3 : ℝ) * x0 * x1^2 +
    (1 : ℝ) * x1^3

def curveN (d e : ℝ) := (1 : ℝ)*d^3*e^0 + (-3 : ℝ)*d^2*e^1 + (3 : ℝ)*d^1*e^2 + (-1 : ℝ)*d^0*e^3

def curveD (d e : ℝ) := (1 : ℝ)*d^3*e^0

theorem formula : ∀ s e : ℝ, secN s e = curveN (s+(1 : ℝ)*e) e ∧ secD s e = curveD (s+(1 : ℝ)*e) e := by
  intro s e
  constructor
  · unfold secN curveN; ring
  · unfold secD curveD; ring

theorem sectionEq : ∀ s e : ℝ, rawN ((1/3 : ℝ)*s) ((1/3 : ℝ)*s) ((1/3 : ℝ)*s) e = secN s e ∧ rawD ((1/3 : ℝ)*s) ((1/3 : ℝ)*s) ((1/3 : ℝ)*s) e = secD s e ∧ (1 : ℝ)*((1/3 : ℝ)*s)+(1 : ℝ)*((1/3 : ℝ)*s)+(1 : ℝ)*((1/3 : ℝ)*s) = s := by
  intro s e
  unfold rawN rawD secN secD
  refine ⟨?_,?_,?_⟩ <;> ring

theorem sectionPositive : ∀ s e : ℝ, 0≤s → 0≤e → 0<s+e → 0<secD s e := by
  intro s e hs he h
  rw [←(sectionEq s e).2.1]
  apply den ((1/3 : ℝ)*s) ((1/3 : ℝ)*s) ((1/3 : ℝ)*s) e (by positivity) (by positivity) (by positivity) (by positivity)
  linarith

theorem attained : ∀ s e : ℝ, 0≤s → 0≤e → 0<s+e → ∃ x0 x1 x2 : ℝ, 0 ≤ x0 ∧ 0 ≤ x1 ∧ 0 ≤ x2 ∧ ((1 : ℝ)*x0+(1 : ℝ)*x1+(1 : ℝ)*x2) = s ∧ rawN x0 x1 x2 e / rawD x0 x1 x2 e = secN s e / secD s e := by
  intro s e hs he hn
  refine ⟨((1/3 : ℝ)*s), ((1/3 : ℝ)*s), ((1/3 : ℝ)*s), by positivity, by positivity, by positivity, ?_, ?_⟩
  · exact (sectionEq s e).2.2
  · rw [(sectionEq s e).1,(sectionEq s e).2.1]

def fGap (x0 x1 x2 x3 : ℝ) :=
    (1 : ℝ) * x0^3 +
    (3 : ℝ) * x0^2 * x1 +
    (3 : ℝ) * x0^2 * x2 +
    (3 : ℝ) * x0 * x1^2 +
    (-21 : ℝ) * x0 * x1 * x2 +
    (3 : ℝ) * x0 * x2^2 +
    (1 : ℝ) * x1^3 +
    (3 : ℝ) * x1^2 * x2 +
    (3 : ℝ) * x1 * x2^2 +
    (1 : ℝ) * x2^3

def fGapL (x0 x1 x2 x3 : ℝ) :=
    (1 : ℝ) * x0^3 +
    (6 : ℝ) * x0^2 * x1 +
    (3 : ℝ) * x0^2 * x2 +
    (12 : ℝ) * x0 * x1^2 +
    (-15 : ℝ) * x0 * x1 * x2 +
    (3 : ℝ) * x0 * x2^2 +
    (8 : ℝ) * x1^3 +
    (-15 : ℝ) * x1^2 * x2 +
    (6 : ℝ) * x1 * x2^2 +
    (1 : ℝ) * x2^3

def fGapLL (x0 x1 x2 x3 : ℝ) :=
    (1 : ℝ) * x0^3 +
    (6 : ℝ) * x0^2 * x1 +
    (9 : ℝ) * x0^2 * x2 +
    (12 : ℝ) * x0 * x1^2 +
    (9 : ℝ) * x0 * x1 * x2 +
    (8 : ℝ) * x1^3 +
    (9 : ℝ) * x1^2 * x2

theorem proofGapLL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fGapLL x0 x1 x2 x3 := by
  unfold fGapLL
  positivity

def fGapLR (x0 x1 x2 x3 : ℝ) :=
    (1 : ℝ) * x0^3 +
    (9 : ℝ) * x0^2 * x1 +
    (3 : ℝ) * x0^2 * x2 +
    (-9 : ℝ) * x0 * x1 * x2 +
    (3 : ℝ) * x0 * x2^2 +
    (9 : ℝ) * x1 * x2^2 +
    (1 : ℝ) * x2^3

def fGapLRL (x0 x1 x2 x3 : ℝ) :=
    (1 : ℝ) * x0^3 +
    (9 : ℝ) * x0^2 * x1 +
    (6 : ℝ) * x0^2 * x2 +
    (9 : ℝ) * x0 * x1 * x2 +
    (12 : ℝ) * x0 * x2^2 +
    (9 : ℝ) * x1 * x2^2 +
    (8 : ℝ) * x2^3

theorem proofGapLRL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fGapLRL x0 x1 x2 x3 := by
  unfold fGapLRL
  positivity

def fGapLRR (x0 x1 x2 x3 : ℝ) :=
    (8 : ℝ) * x0^3 +
    (9 : ℝ) * x0^2 * x1 +
    (12 : ℝ) * x0^2 * x2 +
    (9 : ℝ) * x0 * x1 * x2 +
    (6 : ℝ) * x0 * x2^2 +
    (9 : ℝ) * x1 * x2^2 +
    (1 : ℝ) * x2^3

theorem proofGapLRR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fGapLRR x0 x1 x2 x3 := by
  unfold fGapLRR
  positivity

theorem proofGapLR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fGapLR x0 x1 x2 x3 := by
  rcases le_total (1*x2) (1*x0) with cut | cut
  · have e : fGapLR x0 x1 x2 x3 = fGapLRL (x0 - 1*(x2/1)) x1 (x2/1) x3 := by
      unfold fGapLR fGapLRL
      ring
    rw [e]
    apply proofGapLRL <;> linarith
  · have e : fGapLR x0 x1 x2 x3 = fGapLRR (x0/1) x1 (x2 - 1*(x0/1)) x3 := by
      unfold fGapLR fGapLRR
      ring
    rw [e]
    apply proofGapLRR <;> linarith

theorem proofGapL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fGapL x0 x1 x2 x3 := by
  rcases le_total (1*x2) (1*x1) with cut | cut
  · have e : fGapL x0 x1 x2 x3 = fGapLL x0 (x1 - 1*(x2/1)) (x2/1) x3 := by
      unfold fGapL fGapLL
      ring
    rw [e]
    apply proofGapLL <;> linarith
  · have e : fGapL x0 x1 x2 x3 = fGapLR x0 (x1/1) (x2 - 1*(x1/1)) x3 := by
      unfold fGapL fGapLR
      ring
    rw [e]
    apply proofGapLR <;> linarith

def fGapR (x0 x1 x2 x3 : ℝ) :=
    (8 : ℝ) * x0^3 +
    (12 : ℝ) * x0^2 * x1 +
    (-15 : ℝ) * x0^2 * x2 +
    (6 : ℝ) * x0 * x1^2 +
    (-15 : ℝ) * x0 * x1 * x2 +
    (6 : ℝ) * x0 * x2^2 +
    (1 : ℝ) * x1^3 +
    (3 : ℝ) * x1^2 * x2 +
    (3 : ℝ) * x1 * x2^2 +
    (1 : ℝ) * x2^3

def fGapRL (x0 x1 x2 x3 : ℝ) :=
    (8 : ℝ) * x0^3 +
    (12 : ℝ) * x0^2 * x1 +
    (9 : ℝ) * x0^2 * x2 +
    (6 : ℝ) * x0 * x1^2 +
    (9 : ℝ) * x0 * x1 * x2 +
    (1 : ℝ) * x1^3 +
    (9 : ℝ) * x1^2 * x2

theorem proofGapRL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fGapRL x0 x1 x2 x3 := by
  unfold fGapRL
  positivity

def fGapRR (x0 x1 x2 x3 : ℝ) :=
    (9 : ℝ) * x0 * x1^2 +
    (-9 : ℝ) * x0 * x1 * x2 +
    (9 : ℝ) * x0 * x2^2 +
    (1 : ℝ) * x1^3 +
    (3 : ℝ) * x1^2 * x2 +
    (3 : ℝ) * x1 * x2^2 +
    (1 : ℝ) * x2^3

def fGapRRL (x0 x1 x2 x3 : ℝ) :=
    (9 : ℝ) * x0 * x1^2 +
    (9 : ℝ) * x0 * x1 * x2 +
    (9 : ℝ) * x0 * x2^2 +
    (1 : ℝ) * x1^3 +
    (6 : ℝ) * x1^2 * x2 +
    (12 : ℝ) * x1 * x2^2 +
    (8 : ℝ) * x2^3

theorem proofGapRRL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fGapRRL x0 x1 x2 x3 := by
  unfold fGapRRL
  positivity

def fGapRRR (x0 x1 x2 x3 : ℝ) :=
    (9 : ℝ) * x0 * x1^2 +
    (9 : ℝ) * x0 * x1 * x2 +
    (9 : ℝ) * x0 * x2^2 +
    (8 : ℝ) * x1^3 +
    (12 : ℝ) * x1^2 * x2 +
    (6 : ℝ) * x1 * x2^2 +
    (1 : ℝ) * x2^3

theorem proofGapRRR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fGapRRR x0 x1 x2 x3 := by
  unfold fGapRRR
  positivity

theorem proofGapRR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fGapRR x0 x1 x2 x3 := by
  rcases le_total (1*x2) (1*x1) with cut | cut
  · have e : fGapRR x0 x1 x2 x3 = fGapRRL x0 (x1 - 1*(x2/1)) (x2/1) x3 := by
      unfold fGapRR fGapRRL
      ring
    rw [e]
    apply proofGapRRL <;> linarith
  · have e : fGapRR x0 x1 x2 x3 = fGapRRR x0 (x1/1) (x2 - 1*(x1/1)) x3 := by
      unfold fGapRR fGapRRR
      ring
    rw [e]
    apply proofGapRRR <;> linarith

theorem proofGapR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fGapR x0 x1 x2 x3 := by
  rcases le_total (1*x2) (1*x0) with cut | cut
  · have e : fGapR x0 x1 x2 x3 = fGapRL (x0 - 1*(x2/1)) x1 (x2/1) x3 := by
      unfold fGapR fGapRL
      ring
    rw [e]
    apply proofGapRL <;> linarith
  · have e : fGapR x0 x1 x2 x3 = fGapRR (x0/1) x1 (x2 - 1*(x0/1)) x3 := by
      unfold fGapR fGapRR
      ring
    rw [e]
    apply proofGapRR <;> linarith

theorem proofGap (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fGap x0 x1 x2 x3 := by
  rcases le_total (1*x1) (1*x0) with cut | cut
  · have e : fGap x0 x1 x2 x3 = fGapL (x0 - 1*(x1/1)) (x1/1) x2 x3 := by
      unfold fGap fGapL
      ring
    rw [e]
    apply proofGapL <;> linarith
  · have e : fGap x0 x1 x2 x3 = fGapR (x0/1) (x1 - 1*(x0/1)) x2 x3 := by
      unfold fGap fGapR
      ring
    rw [e]
    apply proofGapR <;> linarith

theorem optimal : ∀ x0 x1 x2 x3 : ℝ, 0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → 0 < x0+x1+x2+x3 → rawN x0 x1 x2 x3 / rawD x0 x1 x2 x3 ≤ secN ((1 : ℝ)*x0+(1 : ℝ)*x1+(1 : ℝ)*x2) x3 / secD ((1 : ℝ)*x0+(1 : ℝ)*x1+(1 : ℝ)*x2) x3 := by
  intro x0 x1 x2 x3 h0 h1 h2 h3 hn
  have dx := den x0 x1 x2 x3 h0 h1 h2 h3 hn
  have ds := sectionPositive ((1 : ℝ)*x0+(1 : ℝ)*x1+(1 : ℝ)*x2) x3 (by positivity) h3 (by linarith)
  have ok := mul_nonneg (proofGap x0 x1 x2 x3 h0 h1 h2 h3) dx.le
  rw [div_le_div_iff₀ dx ds]
  unfold rawN secD secN rawD
  unfold fGap rawD at ok
  linear_combination ok

def fSlope (x0 x1 x2 x3 : ℝ) :=
    (3 : ℝ) * x0^2 * x2^2 +
    (3 : ℝ) * x0^2 * x2 * x3 +
    (1 : ℝ) * x0^2 * x3^2 +
    (3 : ℝ) * x0 * x1 * x2^2 +
    (1 : ℝ) * x0 * x1 * x2 * x3 +
    (1 : ℝ) * x1^2 * x2^2

theorem proofSlope (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fSlope x0 x1 x2 x3 := by
  unfold fSlope
  positivity

theorem monotonicity : ∀ s e t f : ℝ, 0≤s → 0≤e → 0<s+e → 0≤t → 0≤f → 0<t+f → e*t ≤ s*f → secN s e / secD s e ≥ secN t f / secD t f := by
  intro s e t f hs he hx ht hf hy h
  have a := sectionPositive s e hs he hx
  have b := sectionPositive t f ht hf hy
  rw [ge_iff_le,div_le_div_iff₀ b a]
  have ok := mul_nonneg (proofSlope s e t f hs he ht hf) (sub_nonneg.mpr h)
  unfold secN secD
  unfold fSlope at ok
  linear_combination ok

theorem constraints :
    (∀ x0 x1 x2 x3 : ℝ, 0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → 0 < x0+x1+x2+x3 → 0 < rawD x0 x1 x2 x3) ∧
    (rawN (3 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) / rawD (3 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ)) ∧
    (rawN (0 : ℝ) (3 : ℝ) (0 : ℝ) (1 : ℝ) / rawD (0 : ℝ) (3 : ℝ) (0 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ)) ∧
    (rawN (0 : ℝ) (0 : ℝ) (3 : ℝ) (1 : ℝ) / rawD (0 : ℝ) (0 : ℝ) (3 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ)) ∧
    (rawN (3/2 : ℝ) (3/2 : ℝ) (0 : ℝ) (1 : ℝ) / rawD (3/2 : ℝ) (3/2 : ℝ) (0 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ)) ∧
    (rawN (3/2 : ℝ) (0 : ℝ) (3/2 : ℝ) (1 : ℝ) / rawD (3/2 : ℝ) (0 : ℝ) (3/2 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ)) ∧
    (rawN (0 : ℝ) (3/2 : ℝ) (3/2 : ℝ) (1 : ℝ) / rawD (0 : ℝ) (3/2 : ℝ) (3/2 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ)) ∧
    (rawN (2 : ℝ) (1 : ℝ) (0 : ℝ) (1 : ℝ) / rawD (2 : ℝ) (1 : ℝ) (0 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ)) ∧
    (rawN (2 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (2 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ)) ∧
    (rawN (1 : ℝ) (2 : ℝ) (0 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (2 : ℝ) (0 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ)) ∧
    (∀ s e : ℝ, secN s e = curveN (s+(1 : ℝ)*e) e ∧ secD s e = curveD (s+(1 : ℝ)*e) e) ∧
    (∀ s e : ℝ, rawN ((1/3 : ℝ)*s) ((1/3 : ℝ)*s) ((1/3 : ℝ)*s) e = secN s e ∧ rawD ((1/3 : ℝ)*s) ((1/3 : ℝ)*s) ((1/3 : ℝ)*s) e = secD s e ∧ (1 : ℝ)*((1/3 : ℝ)*s)+(1 : ℝ)*((1/3 : ℝ)*s)+(1 : ℝ)*((1/3 : ℝ)*s) = s) ∧
    (∀ s e : ℝ, 0≤s → 0≤e → 0<s+e → 0<secD s e) ∧
    (∀ s e : ℝ, 0≤s → 0≤e → 0<s+e → ∃ x0 x1 x2 : ℝ, 0 ≤ x0 ∧ 0 ≤ x1 ∧ 0 ≤ x2 ∧ ((1 : ℝ)*x0+(1 : ℝ)*x1+(1 : ℝ)*x2) = s ∧ rawN x0 x1 x2 e / rawD x0 x1 x2 e = secN s e / secD s e) ∧
    (∀ x0 x1 x2 x3 : ℝ, 0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → 0 < x0+x1+x2+x3 → rawN x0 x1 x2 x3 / rawD x0 x1 x2 x3 ≤ secN ((1 : ℝ)*x0+(1 : ℝ)*x1+(1 : ℝ)*x2) x3 / secD ((1 : ℝ)*x0+(1 : ℝ)*x1+(1 : ℝ)*x2) x3) ∧
    (∀ s e t f : ℝ, 0≤s → 0≤e → 0<s+e → 0≤t → 0≤f → 0<t+f → e*t ≤ s*f → secN s e / secD s e ≥ secN t f / secD t f) :=
  ⟨den, excluded0, excluded1, excluded2, excluded3, excluded4, excluded5, excluded6, excluded7, excluded8, formula, sectionEq, sectionPositive, attained, optimal, monotonicity⟩

end Generated

#print axioms Generated.constraints
#print axioms GaugeCurve.basePos
#print axioms GaugeCurve.normalize
#print axioms GaugeCurve.allowance
#print axioms GaugeCurve.estimate
#print axioms GaugeCurve.combine
#print axioms GaugeCurve.state
#print axioms GaugeCurve.tangentLine
#print axioms GaugeCurve.at190
#print axioms GaugeCurve.productBounds
#print axioms Tradeoff.simplifyProduct
#print axioms Tradeoff.productMass
#print axioms Tradeoff.asDeficit
#print axioms Tradeoff.assemble
#print axioms Tradeoff.fromSlice
#print axioms Tradeoff.fromSign
