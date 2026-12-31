-- Exact conditional optimum if present. Failed allocations apply only to the sampled weights.
import PhysicsCAS.Tradeoff

noncomputable section
namespace Generated
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

def rawN (x0 x1 x2 : ℝ) := (1 : ℝ) * x0^2 +
    (1 : ℝ) * x1^2 +
    (1 : ℝ) * x2^2

def rawD (x0 x1 x2 : ℝ) := (1 : ℝ) * x0^2 +
    (6 : ℝ) * x0 * x1 +
    (4 : ℝ) * x0 * x2 +
    (9 : ℝ) * x1^2 +
    (12 : ℝ) * x1 * x2 +
    (4 : ℝ) * x2^2

def fDen (x0 x1 x2 : ℝ) :=
    (1 : ℝ) * x0^2 +
    (6 : ℝ) * x0 * x1 +
    (4 : ℝ) * x0 * x2 +
    (9 : ℝ) * x1^2 +
    (12 : ℝ) * x1 * x2 +
    (4 : ℝ) * x2^2

theorem proofDen (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hn : 0 < x0+x1+x2) :
    0 < fDen x0 x1 x2 := by
  unfold fDen
  have nz : 0 < x0 ∨ 0 < x1 ∨ 0 < x2 := by
    by_contra! h
    linarith
  have hp : 0 < (1 : ℝ) * x0^2 +
    (9 : ℝ) * x1^2 +
    (4 : ℝ) * x2^2 := by
    rcases nz with h | h | h <;> positivity
  have hq : 0 ≤ (6 : ℝ) * x0 * x1 +
    (4 : ℝ) * x0 * x2 +
    (12 : ℝ) * x1 * x2 := by positivity
  convert add_pos_of_pos_of_nonneg hp hq using 1
  ring

theorem den : ∀ x0 x1 x2 : ℝ, 0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 < x0+x1+x2 → 0 < rawD x0 x1 x2 := by
  exact proofDen

theorem excluded0 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (3 : ℝ) (0 : ℝ) (0 : ℝ) / rawD (3 : ℝ) (0 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded1 : rawN (1 : ℝ) (2 : ℝ) (0 : ℝ) / rawD (1 : ℝ) (2 : ℝ) (0 : ℝ) < rawN (0 : ℝ) (7/3 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (7/3 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded2 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (3/2 : ℝ) (1/2 : ℝ) (0 : ℝ) / rawD (3/2 : ℝ) (1/2 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded3 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (2 : ℝ) (1/3 : ℝ) (0 : ℝ) / rawD (2 : ℝ) (1/3 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded4 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (1 : ℝ) (2/3 : ℝ) (0 : ℝ) / rawD (1 : ℝ) (2/3 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded5 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (9/4 : ℝ) (1/4 : ℝ) (0 : ℝ) / rawD (9/4 : ℝ) (1/4 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded6 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (3/4 : ℝ) (3/4 : ℝ) (0 : ℝ) / rawD (3/4 : ℝ) (3/4 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded7 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (12/5 : ℝ) (1/5 : ℝ) (0 : ℝ) / rawD (12/5 : ℝ) (1/5 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded8 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (9/5 : ℝ) (2/5 : ℝ) (0 : ℝ) / rawD (9/5 : ℝ) (2/5 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded9 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (6/5 : ℝ) (3/5 : ℝ) (0 : ℝ) / rawD (6/5 : ℝ) (3/5 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded10 : rawN (1 : ℝ) (2 : ℝ) (0 : ℝ) / rawD (1 : ℝ) (2 : ℝ) (0 : ℝ) < rawN (7/5 : ℝ) (28/15 : ℝ) (0 : ℝ) / rawD (7/5 : ℝ) (28/15 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded11 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (5/2 : ℝ) (1/6 : ℝ) (0 : ℝ) / rawD (5/2 : ℝ) (1/6 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded12 : rawN (1 : ℝ) (2 : ℝ) (0 : ℝ) / rawD (1 : ℝ) (2 : ℝ) (0 : ℝ) < rawN (7/6 : ℝ) (35/18 : ℝ) (0 : ℝ) / rawD (7/6 : ℝ) (35/18 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded13 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (18/7 : ℝ) (1/7 : ℝ) (0 : ℝ) / rawD (18/7 : ℝ) (1/7 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded14 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (15/7 : ℝ) (2/7 : ℝ) (0 : ℝ) / rawD (15/7 : ℝ) (2/7 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded15 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (12/7 : ℝ) (3/7 : ℝ) (0 : ℝ) / rawD (12/7 : ℝ) (3/7 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded16 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (9/7 : ℝ) (4/7 : ℝ) (0 : ℝ) / rawD (9/7 : ℝ) (4/7 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded17 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (6/7 : ℝ) (5/7 : ℝ) (0 : ℝ) / rawD (6/7 : ℝ) (5/7 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded18 : rawN (1 : ℝ) (3 : ℝ) (0 : ℝ) / rawD (1 : ℝ) (3 : ℝ) (0 : ℝ) < rawN (10/7 : ℝ) (20/7 : ℝ) (0 : ℝ) / rawD (10/7 : ℝ) (20/7 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded19 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (21/8 : ℝ) (1/8 : ℝ) (0 : ℝ) / rawD (21/8 : ℝ) (1/8 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded20 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (15/8 : ℝ) (3/8 : ℝ) (0 : ℝ) / rawD (15/8 : ℝ) (3/8 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded21 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (9/8 : ℝ) (5/8 : ℝ) (0 : ℝ) / rawD (9/8 : ℝ) (5/8 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded22 : rawN (1 : ℝ) (3 : ℝ) (0 : ℝ) / rawD (1 : ℝ) (3 : ℝ) (0 : ℝ) < rawN (5/4 : ℝ) (35/12 : ℝ) (0 : ℝ) / rawD (5/4 : ℝ) (35/12 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded23 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (8/3 : ℝ) (1/9 : ℝ) (0 : ℝ) / rawD (8/3 : ℝ) (1/9 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded24 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (7/3 : ℝ) (2/9 : ℝ) (0 : ℝ) / rawD (7/3 : ℝ) (2/9 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded25 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (5/3 : ℝ) (4/9 : ℝ) (0 : ℝ) / rawD (5/3 : ℝ) (4/9 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded26 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (4/3 : ℝ) (5/9 : ℝ) (0 : ℝ) / rawD (4/3 : ℝ) (5/9 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded27 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (2/3 : ℝ) (7/9 : ℝ) (0 : ℝ) / rawD (2/3 : ℝ) (7/9 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded28 : rawN (1 : ℝ) (3 : ℝ) (0 : ℝ) / rawD (1 : ℝ) (3 : ℝ) (0 : ℝ) < rawN (10/9 : ℝ) (80/27 : ℝ) (0 : ℝ) / rawD (10/9 : ℝ) (80/27 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded29 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (27/10 : ℝ) (1/10 : ℝ) (0 : ℝ) / rawD (27/10 : ℝ) (1/10 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded30 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (21/10 : ℝ) (3/10 : ℝ) (0 : ℝ) / rawD (21/10 : ℝ) (3/10 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded31 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (9/10 : ℝ) (7/10 : ℝ) (0 : ℝ) / rawD (9/10 : ℝ) (7/10 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

def secN (x0 x1 : ℝ) := (1/10 : ℝ) * x0^2 +
    (1 : ℝ) * x1^2

def secD (x0 x1 : ℝ) := (1 : ℝ) * x0^2 +
    (4 : ℝ) * x0 * x1 +
    (4 : ℝ) * x1^2

def curveN (d e : ℝ) := (1/10 : ℝ)*d^2*e^0 + (-2/5 : ℝ)*d^1*e^1 + (7/5 : ℝ)*d^0*e^2

def curveD (d e : ℝ) := (1 : ℝ)*d^2*e^0

theorem formula : ∀ s e : ℝ, secN s e = curveN (s+(2 : ℝ)*e) e ∧ secD s e = curveD (s+(2 : ℝ)*e) e := by
  intro s e
  constructor
  · unfold secN curveN; ring
  · unfold secD curveD; ring

theorem sectionEq : ∀ s e : ℝ, rawN ((1/10 : ℝ)*s) ((3/10 : ℝ)*s) e = secN s e ∧ rawD ((1/10 : ℝ)*s) ((3/10 : ℝ)*s) e = secD s e ∧ (1 : ℝ)*((1/10 : ℝ)*s)+(3 : ℝ)*((3/10 : ℝ)*s) = s := by
  intro s e
  unfold rawN rawD secN secD
  refine ⟨?_,?_,?_⟩ <;> ring

theorem sectionPositive : ∀ s e : ℝ, 0≤s → 0≤e → 0<s+e → 0<secD s e := by
  intro s e hs he h
  rw [←(sectionEq s e).2.1]
  apply den ((1/10 : ℝ)*s) ((3/10 : ℝ)*s) e (by positivity) (by positivity) (by positivity)
  linarith

theorem attained : ∀ s e : ℝ, 0≤s → 0≤e → 0<s+e → ∃ x0 x1 : ℝ, 0 ≤ x0 ∧ 0 ≤ x1 ∧ ((1 : ℝ)*x0+(3 : ℝ)*x1) = s ∧ rawN x0 x1 e / rawD x0 x1 e = secN s e / secD s e := by
  intro s e hs he hn
  refine ⟨((1/10 : ℝ)*s), ((3/10 : ℝ)*s), by positivity, by positivity, ?_, ?_⟩
  · exact (sectionEq s e).2.2
  · rw [(sectionEq s e).1,(sectionEq s e).2.1]

def fGap (x0 x1 x2 : ℝ) :=
    (9/10 : ℝ) * x0^2 +
    (-3/5 : ℝ) * x0 * x1 +
    (1/10 : ℝ) * x1^2

def fGapL (x0 x1 x2 : ℝ) :=
    (9/10 : ℝ) * x0^2

theorem proofGapL (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) :
    0 ≤ fGapL x0 x1 x2 := by
  unfold fGapL
  positivity

def fGapR (x0 x1 x2 : ℝ) :=
    (1/10 : ℝ) * x1^2

theorem proofGapR (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) :
    0 ≤ fGapR x0 x1 x2 := by
  unfold fGapR
  positivity

theorem proofGap (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) :
    0 ≤ fGap x0 x1 x2 := by
  rcases le_total (1*x1) (3*x0) with cut | cut
  · have e : fGap x0 x1 x2 = fGapL (x0 - 1*(x1/3)) (x1/3) x2 := by
      unfold fGap fGapL
      ring
    rw [e]
    apply proofGapL <;> linarith
  · have e : fGap x0 x1 x2 = fGapR (x0/1) (x1 - 3*(x0/1)) x2 := by
      unfold fGap fGapR
      ring
    rw [e]
    apply proofGapR <;> linarith

theorem optimal : ∀ x0 x1 x2 : ℝ, 0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 < x0+x1+x2 → secN ((1 : ℝ)*x0+(3 : ℝ)*x1) x2 / secD ((1 : ℝ)*x0+(3 : ℝ)*x1) x2 ≤ rawN x0 x1 x2 / rawD x0 x1 x2 := by
  intro x0 x1 x2 h0 h1 h2 hn
  have dx := den x0 x1 x2 h0 h1 h2 hn
  have ds := sectionPositive ((1 : ℝ)*x0+(3 : ℝ)*x1) x2 (by positivity) h2 (by linarith)
  have ok := mul_nonneg (proofGap x0 x1 x2 h0 h1 h2) dx.le
  rw [div_le_div_iff₀ ds dx]
  unfold rawN secD secN rawD
  unfold fGap rawD at ok
  linear_combination ok

theorem rise : ((1 : ℝ))*2 < (3 : ℝ)*2 ∧ secN 3 1 / secD 3 1 < secN 2 2 / secD 2 2 := by
  norm_num [secN,secD]

theorem fall : ((0 : ℝ))*3 < (4 : ℝ)*1 ∧ secN 4 0 / secD 4 0 > secN 3 1 / secD 3 1 := by
  norm_num [secN,secD]

theorem constraints :
    (∀ x0 x1 x2 : ℝ, 0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 < x0+x1+x2 → 0 < rawD x0 x1 x2) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (3 : ℝ) (0 : ℝ) (0 : ℝ) / rawD (3 : ℝ) (0 : ℝ) (0 : ℝ)) ∧
    (rawN (1 : ℝ) (2 : ℝ) (0 : ℝ) / rawD (1 : ℝ) (2 : ℝ) (0 : ℝ) < rawN (0 : ℝ) (7/3 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (7/3 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (3/2 : ℝ) (1/2 : ℝ) (0 : ℝ) / rawD (3/2 : ℝ) (1/2 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (2 : ℝ) (1/3 : ℝ) (0 : ℝ) / rawD (2 : ℝ) (1/3 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (1 : ℝ) (2/3 : ℝ) (0 : ℝ) / rawD (1 : ℝ) (2/3 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (9/4 : ℝ) (1/4 : ℝ) (0 : ℝ) / rawD (9/4 : ℝ) (1/4 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (3/4 : ℝ) (3/4 : ℝ) (0 : ℝ) / rawD (3/4 : ℝ) (3/4 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (12/5 : ℝ) (1/5 : ℝ) (0 : ℝ) / rawD (12/5 : ℝ) (1/5 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (9/5 : ℝ) (2/5 : ℝ) (0 : ℝ) / rawD (9/5 : ℝ) (2/5 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (6/5 : ℝ) (3/5 : ℝ) (0 : ℝ) / rawD (6/5 : ℝ) (3/5 : ℝ) (0 : ℝ)) ∧
    (rawN (1 : ℝ) (2 : ℝ) (0 : ℝ) / rawD (1 : ℝ) (2 : ℝ) (0 : ℝ) < rawN (7/5 : ℝ) (28/15 : ℝ) (0 : ℝ) / rawD (7/5 : ℝ) (28/15 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (5/2 : ℝ) (1/6 : ℝ) (0 : ℝ) / rawD (5/2 : ℝ) (1/6 : ℝ) (0 : ℝ)) ∧
    (rawN (1 : ℝ) (2 : ℝ) (0 : ℝ) / rawD (1 : ℝ) (2 : ℝ) (0 : ℝ) < rawN (7/6 : ℝ) (35/18 : ℝ) (0 : ℝ) / rawD (7/6 : ℝ) (35/18 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (18/7 : ℝ) (1/7 : ℝ) (0 : ℝ) / rawD (18/7 : ℝ) (1/7 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (15/7 : ℝ) (2/7 : ℝ) (0 : ℝ) / rawD (15/7 : ℝ) (2/7 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (12/7 : ℝ) (3/7 : ℝ) (0 : ℝ) / rawD (12/7 : ℝ) (3/7 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (9/7 : ℝ) (4/7 : ℝ) (0 : ℝ) / rawD (9/7 : ℝ) (4/7 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (6/7 : ℝ) (5/7 : ℝ) (0 : ℝ) / rawD (6/7 : ℝ) (5/7 : ℝ) (0 : ℝ)) ∧
    (rawN (1 : ℝ) (3 : ℝ) (0 : ℝ) / rawD (1 : ℝ) (3 : ℝ) (0 : ℝ) < rawN (10/7 : ℝ) (20/7 : ℝ) (0 : ℝ) / rawD (10/7 : ℝ) (20/7 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (21/8 : ℝ) (1/8 : ℝ) (0 : ℝ) / rawD (21/8 : ℝ) (1/8 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (15/8 : ℝ) (3/8 : ℝ) (0 : ℝ) / rawD (15/8 : ℝ) (3/8 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (9/8 : ℝ) (5/8 : ℝ) (0 : ℝ) / rawD (9/8 : ℝ) (5/8 : ℝ) (0 : ℝ)) ∧
    (rawN (1 : ℝ) (3 : ℝ) (0 : ℝ) / rawD (1 : ℝ) (3 : ℝ) (0 : ℝ) < rawN (5/4 : ℝ) (35/12 : ℝ) (0 : ℝ) / rawD (5/4 : ℝ) (35/12 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (8/3 : ℝ) (1/9 : ℝ) (0 : ℝ) / rawD (8/3 : ℝ) (1/9 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (7/3 : ℝ) (2/9 : ℝ) (0 : ℝ) / rawD (7/3 : ℝ) (2/9 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (5/3 : ℝ) (4/9 : ℝ) (0 : ℝ) / rawD (5/3 : ℝ) (4/9 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (4/3 : ℝ) (5/9 : ℝ) (0 : ℝ) / rawD (4/3 : ℝ) (5/9 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (2/3 : ℝ) (7/9 : ℝ) (0 : ℝ) / rawD (2/3 : ℝ) (7/9 : ℝ) (0 : ℝ)) ∧
    (rawN (1 : ℝ) (3 : ℝ) (0 : ℝ) / rawD (1 : ℝ) (3 : ℝ) (0 : ℝ) < rawN (10/9 : ℝ) (80/27 : ℝ) (0 : ℝ) / rawD (10/9 : ℝ) (80/27 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (27/10 : ℝ) (1/10 : ℝ) (0 : ℝ) / rawD (27/10 : ℝ) (1/10 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (21/10 : ℝ) (3/10 : ℝ) (0 : ℝ) / rawD (21/10 : ℝ) (3/10 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) < rawN (9/10 : ℝ) (7/10 : ℝ) (0 : ℝ) / rawD (9/10 : ℝ) (7/10 : ℝ) (0 : ℝ)) ∧
    (∀ s e : ℝ, secN s e = curveN (s+(2 : ℝ)*e) e ∧ secD s e = curveD (s+(2 : ℝ)*e) e) ∧
    (∀ s e : ℝ, rawN ((1/10 : ℝ)*s) ((3/10 : ℝ)*s) e = secN s e ∧ rawD ((1/10 : ℝ)*s) ((3/10 : ℝ)*s) e = secD s e ∧ (1 : ℝ)*((1/10 : ℝ)*s)+(3 : ℝ)*((3/10 : ℝ)*s) = s) ∧
    (∀ s e : ℝ, 0≤s → 0≤e → 0<s+e → 0<secD s e) ∧
    (∀ s e : ℝ, 0≤s → 0≤e → 0<s+e → ∃ x0 x1 : ℝ, 0 ≤ x0 ∧ 0 ≤ x1 ∧ ((1 : ℝ)*x0+(3 : ℝ)*x1) = s ∧ rawN x0 x1 e / rawD x0 x1 e = secN s e / secD s e) ∧
    (∀ x0 x1 x2 : ℝ, 0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 < x0+x1+x2 → secN ((1 : ℝ)*x0+(3 : ℝ)*x1) x2 / secD ((1 : ℝ)*x0+(3 : ℝ)*x1) x2 ≤ rawN x0 x1 x2 / rawD x0 x1 x2) ∧
    (((1 : ℝ))*2 < (3 : ℝ)*2 ∧ secN 3 1 / secD 3 1 < secN 2 2 / secD 2 2) ∧
    (((0 : ℝ))*3 < (4 : ℝ)*1 ∧ secN 4 0 / secD 4 0 > secN 3 1 / secD 3 1) :=
  ⟨den, excluded0, excluded1, excluded2, excluded3, excluded4, excluded5, excluded6, excluded7, excluded8, excluded9, excluded10, excluded11, excluded12, excluded13, excluded14, excluded15, excluded16, excluded17, excluded18, excluded19, excluded20, excluded21, excluded22, excluded23, excluded24, excluded25, excluded26, excluded27, excluded28, excluded29, excluded30, excluded31, formula, sectionEq, sectionPositive, attained, optimal, rise, fall⟩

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
