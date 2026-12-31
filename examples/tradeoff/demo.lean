-- Exact conditional optimum if present. Failed allocations apply only to the sampled weights.
import PhysicsCAS.Tradeoff

noncomputable section
namespace Generated
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

def rawN (x0 x1 x2 x3 : ℝ) := (-1 : ℝ) * x0^2 +
    (3 : ℝ) * x0 * x2 +
    (-43/2 : ℝ) * x0 * x3 +
    (1 : ℝ) * x1^2 +
    (5 : ℝ) * x1 * x2 +
    (43/2 : ℝ) * x1 * x3 +
    (4 : ℝ) * x2^2 +
    (86 : ℝ) * x2 * x3

def rawD (x0 x1 x2 x3 : ℝ) := (1 : ℝ) * x0^2 +
    (4 : ℝ) * x0 * x1 +
    (9 : ℝ) * x0 * x2 +
    (176 : ℝ) * x0 * x3 +
    (4 : ℝ) * x1^2 +
    (15 : ℝ) * x1 * x2 +
    (292 : ℝ) * x1 * x3 +
    (12 : ℝ) * x2^2 +
    (544 : ℝ) * x2 * x3 +
    (6084 : ℝ) * x3^2

def fDen (x0 x1 x2 x3 : ℝ) :=
    (1 : ℝ) * x0^2 +
    (4 : ℝ) * x0 * x1 +
    (9 : ℝ) * x0 * x2 +
    (176 : ℝ) * x0 * x3 +
    (4 : ℝ) * x1^2 +
    (15 : ℝ) * x1 * x2 +
    (292 : ℝ) * x1 * x3 +
    (12 : ℝ) * x2^2 +
    (544 : ℝ) * x2 * x3 +
    (6084 : ℝ) * x3^2

theorem proofDen (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (hn : 0 < x0+x1+x2+x3) :
    0 < fDen x0 x1 x2 x3 := by
  unfold fDen
  have nz : 0 < x0 ∨ 0 < x1 ∨ 0 < x2 ∨ 0 < x3 := by
    by_contra! h
    linarith
  have hp : 0 < (1 : ℝ) * x0^2 +
    (4 : ℝ) * x1^2 +
    (12 : ℝ) * x2^2 +
    (6084 : ℝ) * x3^2 := by
    rcases nz with h | h | h | h <;> positivity
  have hq : 0 ≤ (4 : ℝ) * x0 * x1 +
    (9 : ℝ) * x0 * x2 +
    (176 : ℝ) * x0 * x3 +
    (15 : ℝ) * x1 * x2 +
    (292 : ℝ) * x1 * x3 +
    (544 : ℝ) * x2 * x3 := by positivity
  convert add_pos_of_pos_of_nonneg hp hq using 1
  ring

theorem den : ∀ x0 x1 x2 x3 : ℝ, 0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → 0 < x0+x1+x2+x3 → 0 < rawD x0 x1 x2 x3 := by
  exact proofDen

theorem excluded0 : rawN (2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) / rawD (2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) < rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded1 : rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) < rawN (0 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) := by
  norm_num [rawN,rawD]

def secN (x0 x1 : ℝ) := (1 : ℝ) * x0^2 +
    (43 : ℝ) * x0 * x1

def secD (x0 x1 : ℝ) := (3 : ℝ) * x0^2 +
    (272 : ℝ) * x0 * x1 +
    (6084 : ℝ) * x1^2

def curveN (d e : ℝ) := (1 : ℝ)*d^2*e^0 + (-53 : ℝ)*d^1*e^1 + (240 : ℝ)*d^0*e^2

def curveD (d e : ℝ) := (3 : ℝ)*d^2*e^0 + (-16 : ℝ)*d^1*e^1 + (-60 : ℝ)*d^0*e^2

theorem formula : ∀ s e : ℝ, secN s e = curveN (s+(48 : ℝ)*e) e ∧ secD s e = curveD (s+(48 : ℝ)*e) e := by
  intro s e
  constructor
  · unfold secN curveN; ring
  · unfold secD curveD; ring

theorem sectionEq : ∀ s e : ℝ, rawN ((0 : ℝ)*s) ((0 : ℝ)*s) ((1/2 : ℝ)*s) e = secN s e ∧ rawD ((0 : ℝ)*s) ((0 : ℝ)*s) ((1/2 : ℝ)*s) e = secD s e ∧ (1 : ℝ)*((0 : ℝ)*s)+(2 : ℝ)*((0 : ℝ)*s)+(2 : ℝ)*((1/2 : ℝ)*s) = s := by
  intro s e
  unfold rawN rawD secN secD
  refine ⟨?_,?_,?_⟩ <;> ring

theorem sectionPositive : ∀ s e : ℝ, 0≤s → 0≤e → 0<s+e → 0<secD s e := by
  intro s e hs he h
  rw [←(sectionEq s e).2.1]
  apply den ((0 : ℝ)*s) ((0 : ℝ)*s) ((1/2 : ℝ)*s) e (by positivity) (by positivity) (by positivity) (by positivity)
  linarith

theorem attained : ∀ s e : ℝ, 0≤s → 0≤e → 0<s+e → ∃ x0 x1 x2 : ℝ, 0 ≤ x0 ∧ 0 ≤ x1 ∧ 0 ≤ x2 ∧ ((1 : ℝ)*x0+(2 : ℝ)*x1+(2 : ℝ)*x2) = s ∧ rawN x0 x1 x2 e / rawD x0 x1 x2 e = secN s e / secD s e := by
  intro s e hs he hn
  refine ⟨((0 : ℝ)*s), ((0 : ℝ)*s), ((1/2 : ℝ)*s), by positivity, by positivity, by positivity, ?_, ?_⟩
  · exact (sectionEq s e).2.2
  · rw [(sectionEq s e).1,(sectionEq s e).2.1]

def fGap (x0 x1 x2 x3 : ℝ) :=
    (4 : ℝ) * x0^4 +
    (20 : ℝ) * x0^3 * x1 +
    (16 : ℝ) * x0^3 * x2 +
    (1111/2 : ℝ) * x0^3 * x3 +
    (33 : ℝ) * x0^2 * x1^2 +
    (48 : ℝ) * x0^2 * x1 * x2 +
    (3983/2 : ℝ) * x0^2 * x1 * x3 +
    (16 : ℝ) * x0^2 * x2^2 +
    (1449 : ℝ) * x0^2 * x2 * x3 +
    (25584 : ℝ) * x0^2 * x3^2 +
    (20 : ℝ) * x0 * x1^3 +
    (36 : ℝ) * x0 * x1^2 * x2 +
    (2116 : ℝ) * x0 * x1^2 * x3 +
    (16 : ℝ) * x0 * x1 * x2^2 +
    (2749 : ℝ) * x0 * x1 * x2 * x3 +
    (57876 : ℝ) * x0 * x1 * x3^2 +
    (676 : ℝ) * x0 * x2^2 * x3 +
    (32916 : ℝ) * x0 * x2 * x3^2 +
    (392418 : ℝ) * x0 * x3^3 +
    (4 : ℝ) * x1^4 +
    (8 : ℝ) * x1^3 * x2 +
    (710 : ℝ) * x1^3 * x3 +
    (4 : ℝ) * x1^2 * x2^2 +
    (1334 : ℝ) * x1^2 * x2 * x3 +
    (31668 : ℝ) * x1^2 * x3^2 +
    (624 : ℝ) * x1 * x2^2 * x3 +
    (31668 : ℝ) * x1 * x2 * x3^2 +
    (392418 : ℝ) * x1 * x3^3

theorem proofGap (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fGap x0 x1 x2 x3 := by
  unfold fGap
  positivity

theorem optimal : ∀ x0 x1 x2 x3 : ℝ, 0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → 0 < x0+x1+x2+x3 → rawN x0 x1 x2 x3 / rawD x0 x1 x2 x3 ≤ secN ((1 : ℝ)*x0+(2 : ℝ)*x1+(2 : ℝ)*x2) x3 / secD ((1 : ℝ)*x0+(2 : ℝ)*x1+(2 : ℝ)*x2) x3 := by
  intro x0 x1 x2 x3 h0 h1 h2 h3 hn
  have dx := den x0 x1 x2 x3 h0 h1 h2 h3 hn
  have ds := sectionPositive ((1 : ℝ)*x0+(2 : ℝ)*x1+(2 : ℝ)*x2) x3 (by positivity) h3 (by linarith)
  have ok := proofGap x0 x1 x2 x3 h0 h1 h2 h3
  rw [div_le_div_iff₀ dx ds]
  unfold rawN secD secN rawD
  unfold fGap at ok
  linear_combination ok

def fSlope (x0 x1 x2 x3 : ℝ) :=
    (143 : ℝ) * x0 * x2 +
    (6084 : ℝ) * x0 * x3 +
    (6084 : ℝ) * x1 * x2 +
    (261612 : ℝ) * x1 * x3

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

namespace PriceProof
def fRoot (x0 x1 x2 x3 : ℝ) :=
    (17855813/7225344 : ℝ) * x0^3 +
    (509427/57344 : ℝ) * x0^2 * x1 +
    (-2708015/200704 : ℝ) * x0^2 * x2 +
    (764005/7225344 : ℝ) * x0^2 * x3 +
    (44255/4704 : ℝ) * x0 * x1^2 +
    (-3027931/150528 : ℝ) * x0 * x1 * x2 +
    (22393/36864 : ℝ) * x0 * x1 * x3 +
    (492869/150528 : ℝ) * x0 * x2^2 +
    (513659/903168 : ℝ) * x0 * x2 * x3 +
    (37787/7225344 : ℝ) * x0 * x3^2 +
    (158489/225792 : ℝ) * x1^3 +
    (-42311/9408 : ℝ) * x1^2 * x2 +
    (150071/225792 : ℝ) * x1^2 * x3 +
    (1039229/25088 : ℝ) * x1 * x2^2 +
    (794819/451584 : ℝ) * x1 * x2 * x3 +
    (6803/516096 : ℝ) * x1 * x3^2 +
    (5037715/112896 : ℝ) * x2^3 +
    (725845/451584 : ℝ) * x2^2 * x3 +
    (33661/1806336 : ℝ) * x2 * x3^2 +
    (169/2408448 : ℝ) * x3^3
def gRoot (x0 x1 x2 x3 : ℝ) :=
    (-10142395/7225344 : ℝ) * x0^3 +
    (487923/57344 : ℝ) * x0^2 * x1 +
    (2710993/200704 : ℝ) * x0^2 * x2 +
    (1667173/7225344 : ℝ) * x0^2 * x3 +
    (97175/4704 : ℝ) * x0 * x1^2 +
    (1262117/150528 : ℝ) * x0 * x1 * x2 +
    (27001/36864 : ℝ) * x0 * x1 * x3 +
    (-6431419/150528 : ℝ) * x0 * x2^2 +
    (62075/903168 : ℝ) * x0 * x2 * x3 +
    (37787/7225344 : ℝ) * x0 * x3^2 +
    (-1422055/225792 : ℝ) * x1^3 +
    (-522119/9408 : ℝ) * x1^2 * x2 +
    (93623/225792 : ℝ) * x1^2 * x3 +
    (-1268867/25088 : ℝ) * x1 * x2^2 +
    (343235/451584 : ℝ) * x1 * x2 * x3 +
    (6803/516096 : ℝ) * x1 * x3^2 +
    (5037715/112896 : ℝ) * x2^3 +
    (725845/451584 : ℝ) * x2^2 * x3 +
    (33661/1806336 : ℝ) * x2 * x3^2 +
    (169/2408448 : ℝ) * x3^3
def fRootL (x0 x1 x2 x3 : ℝ) :=
    (17855813/7225344 : ℝ) * x0^3 +
    (509427/57344 : ℝ) * x0^2 * x1 +
    (1216471/75264 : ℝ) * x0^2 * x2 +
    (764005/7225344 : ℝ) * x0^2 * x3 +
    (44255/4704 : ℝ) * x0 * x1^2 +
    (1917509/37632 : ℝ) * x0 * x1 * x2 +
    (22393/36864 : ℝ) * x0 * x1 * x3 +
    (131287/9408 : ℝ) * x0 * x2^2 +
    (13309/9408 : ℝ) * x0 * x2 * x3 +
    (37787/7225344 : ℝ) * x0 * x3^2 +
    (158489/225792 : ℝ) * x1^3 +
    (311729/9408 : ℝ) * x1^2 * x2 +
    (150071/225792 : ℝ) * x1^2 * x3 +
    (484987/4704 : ℝ) * x1 * x2^2 +
    (157673/37632 : ℝ) * x1 * x2 * x3 +
    (6803/516096 : ℝ) * x1 * x3^2 +
    (52441/9408 : ℝ) * x2^2 * x3 +
    (2977/75264 : ℝ) * x2 * x3^2 +
    (169/2408448 : ℝ) * x3^3
def gRootL (x0 x1 x2 x3 : ℝ) :=
    (-10142395/7225344 : ℝ) * x0^3 +
    (487923/57344 : ℝ) * x0^2 * x1 +
    (-251177/75264 : ℝ) * x0^2 * x2 +
    (1667173/7225344 : ℝ) * x0^2 * x3 +
    (97175/4704 : ℝ) * x0 * x1^2 +
    (2877125/37632 : ℝ) * x0 * x1 * x2 +
    (27001/36864 : ℝ) * x0 * x1 * x3 +
    (-19241/9408 : ℝ) * x0 * x2^2 +
    (18013/9408 : ℝ) * x0 * x2 * x3 +
    (37787/7225344 : ℝ) * x0 * x3^2 +
    (-1422055/225792 : ℝ) * x1^3 +
    (255281/9408 : ℝ) * x1^2 * x2 +
    (93623/225792 : ℝ) * x1^2 * x3 +
    (560251/4704 : ℝ) * x1 * x2^2 +
    (138857/37632 : ℝ) * x1 * x2 * x3 +
    (6803/516096 : ℝ) * x1 * x3^2 +
    (52441/9408 : ℝ) * x2^2 * x3 +
    (2977/75264 : ℝ) * x2 * x3^2 +
    (169/2408448 : ℝ) * x3^3
theorem checkRootL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootL x0 x1 x2 x3 ∨ 0 ≤ gRootL x0 x1 x2 x3 := by
  left
  unfold fRootL
  positivity
def fRootR (x0 x1 x2 x3 : ℝ) :=
    (484987/4704 : ℝ) * x0^2 * x1 +
    (-131287/2352 : ℝ) * x0^2 * x2 +
    (52441/9408 : ℝ) * x0^2 * x3 +
    (311729/9408 : ℝ) * x0 * x1^2 +
    (22439/9408 : ℝ) * x0 * x1 * x2 +
    (157673/37632 : ℝ) * x0 * x1 * x3 +
    (230441/1568 : ℝ) * x0 * x2^2 +
    (527/96 : ℝ) * x0 * x2 * x3 +
    (2977/75264 : ℝ) * x0 * x3^2 +
    (158489/225792 : ℝ) * x1^3 +
    (-42311/9408 : ℝ) * x1^2 * x2 +
    (150071/225792 : ℝ) * x1^2 * x3 +
    (1039229/25088 : ℝ) * x1 * x2^2 +
    (794819/451584 : ℝ) * x1 * x2 * x3 +
    (6803/516096 : ℝ) * x1 * x3^2 +
    (5037715/112896 : ℝ) * x2^3 +
    (725845/451584 : ℝ) * x2^2 * x3 +
    (33661/1806336 : ℝ) * x2 * x3^2 +
    (169/2408448 : ℝ) * x3^3
def gRootR (x0 x1 x2 x3 : ℝ) :=
    (560251/4704 : ℝ) * x0^2 * x1 +
    (19241/2352 : ℝ) * x0^2 * x2 +
    (52441/9408 : ℝ) * x0^2 * x3 +
    (255281/9408 : ℝ) * x0 * x1^2 +
    (-636121/9408 : ℝ) * x0 * x1 * x2 +
    (138857/37632 : ℝ) * x0 * x1 * x3 +
    (-58071/1568 : ℝ) * x0 * x2^2 +
    (335/96 : ℝ) * x0 * x2 * x3 +
    (2977/75264 : ℝ) * x0 * x3^2 +
    (-1422055/225792 : ℝ) * x1^3 +
    (-522119/9408 : ℝ) * x1^2 * x2 +
    (93623/225792 : ℝ) * x1^2 * x3 +
    (-1268867/25088 : ℝ) * x1 * x2^2 +
    (343235/451584 : ℝ) * x1 * x2 * x3 +
    (6803/516096 : ℝ) * x1 * x3^2 +
    (5037715/112896 : ℝ) * x2^3 +
    (725845/451584 : ℝ) * x2^2 * x3 +
    (33661/1806336 : ℝ) * x2 * x3^2 +
    (169/2408448 : ℝ) * x3^3
def fRootRL (x0 x1 x2 x3 : ℝ) :=
    (484987/4704 : ℝ) * x0^2 * x1 +
    (170341/672 : ℝ) * x0^2 * x2 +
    (52441/9408 : ℝ) * x0^2 * x3 +
    (311729/9408 : ℝ) * x0 * x1^2 +
    (1892813/9408 : ℝ) * x0 * x1 * x2 +
    (157673/37632 : ℝ) * x0 * x1 * x3 +
    (50661/112 : ℝ) * x0 * x2^2 +
    (679603/37632 : ℝ) * x0 * x2 * x3 +
    (2977/75264 : ℝ) * x0 * x3^2 +
    (158489/225792 : ℝ) * x1^3 +
    (136979/75264 : ℝ) * x1^2 * x2 +
    (150071/225792 : ℝ) * x1^2 * x3 +
    (104715/3136 : ℝ) * x1 * x2^2 +
    (2595671/451584 : ℝ) * x1 * x2 * x3 +
    (6803/516096 : ℝ) * x1 * x3^2 +
    (297095/2016 : ℝ) * x2^3 +
    (1452895/112896 : ℝ) * x2^2 * x3 +
    (210185/3612672 : ℝ) * x2 * x3^2 +
    (169/2408448 : ℝ) * x3^3
def gRootRL (x0 x1 x2 x3 : ℝ) :=
    (560251/4704 : ℝ) * x0^2 * x1 +
    (245605/672 : ℝ) * x0^2 * x2 +
    (52441/9408 : ℝ) * x0^2 * x3 +
    (255281/9408 : ℝ) * x0 * x1^2 +
    (895565/9408 : ℝ) * x0 * x1 * x2 +
    (138857/37632 : ℝ) * x0 * x1 * x3 +
    (485/112 : ℝ) * x0 * x2^2 +
    (547891/37632 : ℝ) * x0 * x2 * x3 +
    (2977/75264 : ℝ) * x0 * x3^2 +
    (-1422055/225792 : ℝ) * x1^3 +
    (-8443117/75264 : ℝ) * x1^2 * x2 +
    (93623/225792 : ℝ) * x1^2 * x3 +
    (-1736117/3136 : ℝ) * x1 * x2^2 +
    (1466711/451584 : ℝ) * x1 * x2 * x3 +
    (6803/516096 : ℝ) * x1 * x3^2 +
    (-1565689/2016 : ℝ) * x2^3 +
    (860191/112896 : ℝ) * x2^2 * x3 +
    (210185/3612672 : ℝ) * x2 * x3^2 +
    (169/2408448 : ℝ) * x3^3
theorem checkRootRL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootRL x0 x1 x2 x3 ∨ 0 ≤ gRootRL x0 x1 x2 x3 := by
  left
  unfold fRootRL
  positivity
def fRootRR (x0 x1 x2 x3 : ℝ) :=
    (170341/672 : ℝ) * x0^2 * x1 +
    (-131287/2352 : ℝ) * x0^2 * x2 +
    (52441/9408 : ℝ) * x0^2 * x3 +
    (50661/112 : ℝ) * x0 * x1^2 +
    (944203/3136 : ℝ) * x0 * x1 * x2 +
    (679603/37632 : ℝ) * x0 * x1 * x3 +
    (230441/1568 : ℝ) * x0 * x2^2 +
    (527/96 : ℝ) * x0 * x2 * x3 +
    (2977/75264 : ℝ) * x0 * x3^2 +
    (297095/2016 : ℝ) * x1^3 +
    (3216895/9408 : ℝ) * x1^2 * x2 +
    (1452895/112896 : ℝ) * x1^2 * x3 +
    (19428491/75264 : ℝ) * x1 * x2^2 +
    (548021/64512 : ℝ) * x1 * x2 * x3 +
    (210185/3612672 : ℝ) * x1 * x3^2 +
    (5037715/112896 : ℝ) * x2^3 +
    (725845/451584 : ℝ) * x2^2 * x3 +
    (33661/1806336 : ℝ) * x2 * x3^2 +
    (169/2408448 : ℝ) * x3^3
def gRootRR (x0 x1 x2 x3 : ℝ) :=
    (245605/672 : ℝ) * x0^2 * x1 +
    (19241/2352 : ℝ) * x0^2 * x2 +
    (52441/9408 : ℝ) * x0^2 * x3 +
    (485/112 : ℝ) * x0 * x1^2 +
    (-868405/3136 : ℝ) * x0 * x1 * x2 +
    (547891/37632 : ℝ) * x0 * x1 * x3 +
    (-58071/1568 : ℝ) * x0 * x2^2 +
    (335/96 : ℝ) * x0 * x2 * x3 +
    (2977/75264 : ℝ) * x0 * x3^2 +
    (-1565689/2016 : ℝ) * x1^3 +
    (-6294593/9408 : ℝ) * x1^2 * x2 +
    (860191/112896 : ℝ) * x1^2 * x3 +
    (-1344373/75264 : ℝ) * x1 * x2^2 +
    (354485/64512 : ℝ) * x1 * x2 * x3 +
    (210185/3612672 : ℝ) * x1 * x3^2 +
    (5037715/112896 : ℝ) * x2^3 +
    (725845/451584 : ℝ) * x2^2 * x3 +
    (33661/1806336 : ℝ) * x2 * x3^2 +
    (169/2408448 : ℝ) * x3^3
def fRootRRL (x0 x1 x2 x3 : ℝ) :=
    (170341/672 : ℝ) * x0^2 * x1 +
    (-131287/2352 : ℝ) * x0^2 * x2 +
    (52441/9408 : ℝ) * x0^2 * x3 +
    (80581/84 : ℝ) * x0 * x1^2 +
    (1782313/9408 : ℝ) * x0 * x1 * x2 +
    (366377/12544 : ℝ) * x0 * x1 * x3 +
    (230441/1568 : ℝ) * x0 * x2^2 +
    (527/96 : ℝ) * x0 * x2 * x3 +
    (2977/75264 : ℝ) * x0 * x3^2 +
    (107501/126 : ℝ) * x1^3 +
    (460363/784 : ℝ) * x1^2 * x2 +
    (1030249/28224 : ℝ) * x1^2 * x3 +
    (30489659/75264 : ℝ) * x1 * x2^2 +
    (902165/64512 : ℝ) * x1 * x2 * x3 +
    (353081/3612672 : ℝ) * x1 * x3^2 +
    (5037715/112896 : ℝ) * x2^3 +
    (725845/451584 : ℝ) * x2^2 * x3 +
    (33661/1806336 : ℝ) * x2 * x3^2 +
    (169/2408448 : ℝ) * x3^3
def gRootRRL (x0 x1 x2 x3 : ℝ) :=
    (245605/672 : ℝ) * x0^2 * x1 +
    (19241/2352 : ℝ) * x0^2 * x2 +
    (52441/9408 : ℝ) * x0^2 * x3 +
    (61765/84 : ℝ) * x0 * x1^2 +
    (-2451287/9408 : ℝ) * x0 * x1 * x2 +
    (322473/12544 : ℝ) * x0 * x1 * x3 +
    (-58071/1568 : ℝ) * x0 * x2^2 +
    (335/96 : ℝ) * x0 * x2 * x3 +
    (2977/75264 : ℝ) * x0 * x3^2 +
    (-51259/126 : ℝ) * x1^3 +
    (-735237/784 : ℝ) * x1^2 * x2 +
    (783289/28224 : ℝ) * x1^2 * x3 +
    (-4131781/75264 : ℝ) * x1 * x2^2 +
    (579605/64512 : ℝ) * x1 * x2 * x3 +
    (353081/3612672 : ℝ) * x1 * x3^2 +
    (5037715/112896 : ℝ) * x2^3 +
    (725845/451584 : ℝ) * x2^2 * x3 +
    (33661/1806336 : ℝ) * x2 * x3^2 +
    (169/2408448 : ℝ) * x3^3
def fRootRRLL (x0 x1 x2 x3 : ℝ) :=
    (170341/672 : ℝ) * x0^2 * x1 +
    (-131287/2352 : ℝ) * x0^2 * x2 +
    (52441/9408 : ℝ) * x0^2 * x3 +
    (492665/336 : ℝ) * x0 * x1^2 +
    (732017/9408 : ℝ) * x0 * x1 * x2 +
    (1518659/37632 : ℝ) * x0 * x1 * x3 +
    (230441/1568 : ℝ) * x0 * x2^2 +
    (527/96 : ℝ) * x0 * x2 * x3 +
    (2977/75264 : ℝ) * x0 * x3^2 +
    (4164983/2016 : ℝ) * x1^3 +
    (2260507/3136 : ℝ) * x1^2 * x2 +
    (8047681/112896 : ℝ) * x1^2 * x3 +
    (41550827/75264 : ℝ) * x1 * x2^2 +
    (1256309/64512 : ℝ) * x1 * x2 * x3 +
    (495977/3612672 : ℝ) * x1 * x3^2 +
    (5037715/112896 : ℝ) * x2^3 +
    (725845/451584 : ℝ) * x2^2 * x3 +
    (33661/1806336 : ℝ) * x2 * x3^2 +
    (169/2408448 : ℝ) * x3^3
def gRootRRLL (x0 x1 x2 x3 : ℝ) :=
    (245605/672 : ℝ) * x0^2 * x1 +
    (19241/2352 : ℝ) * x0^2 * x2 +
    (52441/9408 : ℝ) * x0^2 * x3 +
    (492665/336 : ℝ) * x0 * x1^2 +
    (-2297359/9408 : ℝ) * x0 * x1 * x2 +
    (1386947/37632 : ℝ) * x0 * x1 * x3 +
    (-58071/1568 : ℝ) * x0 * x2^2 +
    (335/96 : ℝ) * x0 * x2 * x3 +
    (2977/75264 : ℝ) * x0 * x3^2 +
    (1399031/2016 : ℝ) * x1^3 +
    (-3732389/3136 : ℝ) * x1^2 * x2 +
    (6664705/112896 : ℝ) * x1^2 * x3 +
    (-6919189/75264 : ℝ) * x1 * x2^2 +
    (804725/64512 : ℝ) * x1 * x2 * x3 +
    (495977/3612672 : ℝ) * x1 * x3^2 +
    (5037715/112896 : ℝ) * x2^3 +
    (725845/451584 : ℝ) * x2^2 * x3 +
    (33661/1806336 : ℝ) * x2 * x3^2 +
    (169/2408448 : ℝ) * x3^3
def fRootRRLLL (x0 x1 x2 x3 : ℝ) :=
    (170341/672 : ℝ) * x0^2 * x1 +
    (-131287/1176 : ℝ) * x0^2 * x2 +
    (52441/9408 : ℝ) * x0^2 * x3 +
    (492665/336 : ℝ) * x0 * x1^2 +
    (4218629/1568 : ℝ) * x0 * x1 * x2 +
    (1518659/37632 : ℝ) * x0 * x1 * x3 +
    (-621547/1176 : ℝ) * x0 * x2^2 +
    (104617/1568 : ℝ) * x0 * x2 * x3 +
    (2977/75264 : ℝ) * x0 * x3^2 +
    (4164983/2016 : ℝ) * x1^3 +
    (41268071/4704 : ℝ) * x1^2 * x2 +
    (8047681/112896 : ℝ) * x1^2 * x3 +
    (175429867/18816 : ℝ) * x1 * x2^2 +
    (54353933/225792 : ℝ) * x1 * x2 * x3 +
    (495977/3612672 : ℝ) * x1 * x3^2 +
    (7130995/14112 : ℝ) * x2^3 +
    (22655665/112896 : ℝ) * x2^2 * x3 +
    (212281/903168 : ℝ) * x2 * x3^2 +
    (169/2408448 : ℝ) * x3^3
def gRootRRLLL (x0 x1 x2 x3 : ℝ) :=
    (245605/672 : ℝ) * x0^2 * x1 +
    (19241/1176 : ℝ) * x0^2 * x2 +
    (52441/9408 : ℝ) * x0^2 * x3 +
    (492665/336 : ℝ) * x0 * x1^2 +
    (4964997/1568 : ℝ) * x0 * x1 * x2 +
    (1386947/37632 : ℝ) * x0 * x1 * x3 +
    (18197/1176 : ℝ) * x0 * x2^2 +
    (98345/1568 : ℝ) * x0 * x2 * x3 +
    (2977/75264 : ℝ) * x0 * x3^2 +
    (1399031/2016 : ℝ) * x1^3 +
    (23289383/4704 : ℝ) * x1^2 * x2 +
    (6664705/112896 : ℝ) * x1^2 * x3 +
    (119057131/18816 : ℝ) * x1 * x2^2 +
    (47241485/225792 : ℝ) * x1 * x2 * x3 +
    (495977/3612672 : ℝ) * x1 * x3^2 +
    (357235/14112 : ℝ) * x2^3 +
    (20397745/112896 : ℝ) * x2^2 * x3 +
    (212281/903168 : ℝ) * x2 * x3^2 +
    (169/2408448 : ℝ) * x3^3
theorem checkRootRRLLL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootRRLLL x0 x1 x2 x3 ∨ 0 ≤ gRootRRLLL x0 x1 x2 x3 := by
  right
  unfold gRootRRLLL
  positivity
def fRootRRLLR (x0 x1 x2 x3 : ℝ) :=
    (7130995/14112 : ℝ) * x0^3 +
    (175429867/18816 : ℝ) * x0^2 * x1 +
    (6520645/3136 : ℝ) * x0^2 * x2 +
    (22655665/112896 : ℝ) * x0^2 * x3 +
    (41268071/4704 : ℝ) * x0 * x1^2 +
    (6981571/2688 : ℝ) * x0 * x1 * x2 +
    (54353933/225792 : ℝ) * x0 * x1 * x3 +
    (18864175/18816 : ℝ) * x0 * x2^2 +
    (3824605/112896 : ℝ) * x0 * x2 * x3 +
    (212281/903168 : ℝ) * x0 * x3^2 +
    (4164983/2016 : ℝ) * x1^3 +
    (2260507/3136 : ℝ) * x1^2 * x2 +
    (8047681/112896 : ℝ) * x1^2 * x3 +
    (41550827/75264 : ℝ) * x1 * x2^2 +
    (1256309/64512 : ℝ) * x1 * x2 * x3 +
    (495977/3612672 : ℝ) * x1 * x3^2 +
    (5037715/112896 : ℝ) * x2^3 +
    (725845/451584 : ℝ) * x2^2 * x3 +
    (33661/1806336 : ℝ) * x2 * x3^2 +
    (169/2408448 : ℝ) * x3^3
def gRootRRLLR (x0 x1 x2 x3 : ℝ) :=
    (357235/14112 : ℝ) * x0^3 +
    (119057131/18816 : ℝ) * x0^2 * x1 +
    (-2235/3136 : ℝ) * x0^2 * x2 +
    (20397745/112896 : ℝ) * x0^2 * x3 +
    (23289383/4704 : ℝ) * x0 * x1^2 +
    (-4270397/2688 : ℝ) * x0 * x1 * x2 +
    (47241485/225792 : ℝ) * x0 * x1 * x3 +
    (1553455/18816 : ℝ) * x0 * x2^2 +
    (2695645/112896 : ℝ) * x0 * x2 * x3 +
    (212281/903168 : ℝ) * x0 * x3^2 +
    (1399031/2016 : ℝ) * x1^3 +
    (-3732389/3136 : ℝ) * x1^2 * x2 +
    (6664705/112896 : ℝ) * x1^2 * x3 +
    (-6919189/75264 : ℝ) * x1 * x2^2 +
    (804725/64512 : ℝ) * x1 * x2 * x3 +
    (495977/3612672 : ℝ) * x1 * x3^2 +
    (5037715/112896 : ℝ) * x2^3 +
    (725845/451584 : ℝ) * x2^2 * x3 +
    (33661/1806336 : ℝ) * x2 * x3^2 +
    (169/2408448 : ℝ) * x3^3
theorem checkRootRRLLR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootRRLLR x0 x1 x2 x3 ∨ 0 ≤ gRootRRLLR x0 x1 x2 x3 := by
  left
  unfold fRootRRLLR
  positivity
theorem checkRootRRLL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootRRLL x0 x1 x2 x3 ∨ 0 ≤ gRootRRLL x0 x1 x2 x3 := by
  rcases le_total (5*x2) (2*x0) with cut | cut
  · have feq : fRootRRLL x0 x1 x2 x3 = fRootRRLLL (x0-5*(x2/2)) x1 (x2/2) x3 := by
      unfold fRootRRLL fRootRRLLL
      ring
    have geq : gRootRRLL x0 x1 x2 x3 = gRootRRLLL (x0-5*(x2/2)) x1 (x2/2) x3 := by
      unfold gRootRRLL gRootRRLLL
      ring
    rw [feq, geq]
    apply checkRootRRLLL <;> linarith
  · have feq : fRootRRLL x0 x1 x2 x3 = fRootRRLLR (x0/5) x1 (x2-2*(x0/5)) x3 := by
      unfold fRootRRLL fRootRRLLR
      ring
    have geq : gRootRRLL x0 x1 x2 x3 = gRootRRLLR (x0/5) x1 (x2-2*(x0/5)) x3 := by
      unfold gRootRRLL gRootRRLLR
      ring
    rw [feq, geq]
    apply checkRootRRLLR <;> linarith
def fRootRRLR (x0 x1 x2 x3 : ℝ) :=
    (4164983/2016 : ℝ) * x0^3 +
    (3179653/672 : ℝ) * x0^2 * x1 +
    (2260507/3136 : ℝ) * x0^2 * x2 +
    (8047681/112896 : ℝ) * x0^2 * x3 +
    (295583/84 : ℝ) * x0 * x1^2 +
    (12831025/9408 : ℝ) * x0 * x1 * x2 +
    (11539385/112896 : ℝ) * x0 * x1 * x3 +
    (41550827/75264 : ℝ) * x0 * x2^2 +
    (1256309/64512 : ℝ) * x0 * x2 * x3 +
    (495977/3612672 : ℝ) * x0 * x3^2 +
    (107501/126 : ℝ) * x1^3 +
    (460363/784 : ℝ) * x1^2 * x2 +
    (1030249/28224 : ℝ) * x1^2 * x3 +
    (30489659/75264 : ℝ) * x1 * x2^2 +
    (902165/64512 : ℝ) * x1 * x2 * x3 +
    (353081/3612672 : ℝ) * x1 * x3^2 +
    (5037715/112896 : ℝ) * x2^3 +
    (725845/451584 : ℝ) * x2^2 * x3 +
    (33661/1806336 : ℝ) * x2 * x3^2 +
    (169/2408448 : ℝ) * x3^3
def gRootRRLR (x0 x1 x2 x3 : ℝ) :=
    (1399031/2016 : ℝ) * x0^3 +
    (413701/672 : ℝ) * x0^2 * x1 +
    (-3732389/3136 : ℝ) * x0^2 * x2 +
    (6664705/112896 : ℝ) * x0^2 * x3 +
    (-40753/84 : ℝ) * x0 * x1^2 +
    (-20096975/9408 : ℝ) * x0 * x1 * x2 +
    (9168569/112896 : ℝ) * x0 * x1 * x3 +
    (-6919189/75264 : ℝ) * x0 * x2^2 +
    (804725/64512 : ℝ) * x0 * x2 * x3 +
    (495977/3612672 : ℝ) * x0 * x3^2 +
    (-51259/126 : ℝ) * x1^3 +
    (-735237/784 : ℝ) * x1^2 * x2 +
    (783289/28224 : ℝ) * x1^2 * x3 +
    (-4131781/75264 : ℝ) * x1 * x2^2 +
    (579605/64512 : ℝ) * x1 * x2 * x3 +
    (353081/3612672 : ℝ) * x1 * x3^2 +
    (5037715/112896 : ℝ) * x2^3 +
    (725845/451584 : ℝ) * x2^2 * x3 +
    (33661/1806336 : ℝ) * x2 * x3^2 +
    (169/2408448 : ℝ) * x3^3
theorem checkRootRRLR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootRRLR x0 x1 x2 x3 ∨ 0 ≤ gRootRRLR x0 x1 x2 x3 := by
  left
  unfold fRootRRLR
  positivity
theorem checkRootRRL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootRRL x0 x1 x2 x3 ∨ 0 ≤ gRootRRL x0 x1 x2 x3 := by
  rcases le_total (1*x1) (1*x0) with cut | cut
  · have feq : fRootRRL x0 x1 x2 x3 = fRootRRLL (x0-1*(x1/1)) (x1/1) x2 x3 := by
      unfold fRootRRL fRootRRLL
      ring
    have geq : gRootRRL x0 x1 x2 x3 = gRootRRLL (x0-1*(x1/1)) (x1/1) x2 x3 := by
      unfold gRootRRL gRootRRLL
      ring
    rw [feq, geq]
    apply checkRootRRLL <;> linarith
  · have feq : fRootRRL x0 x1 x2 x3 = fRootRRLR (x0/1) (x1-1*(x0/1)) x2 x3 := by
      unfold fRootRRL fRootRRLR
      ring
    have geq : gRootRRL x0 x1 x2 x3 = gRootRRLR (x0/1) (x1-1*(x0/1)) x2 x3 := by
      unfold gRootRRL gRootRRLR
      ring
    rw [feq, geq]
    apply checkRootRRLR <;> linarith
def fRootRRR (x0 x1 x2 x3 : ℝ) :=
    (107501/126 : ℝ) * x0^3 +
    (6401/4 : ℝ) * x0^2 * x1 +
    (460363/784 : ℝ) * x0^2 * x2 +
    (1030249/28224 : ℝ) * x0^2 * x3 +
    (601061/672 : ℝ) * x0 * x1^2 +
    (9266399/9408 : ℝ) * x0 * x1 * x2 +
    (4944599/112896 : ℝ) * x0 * x1 * x3 +
    (30489659/75264 : ℝ) * x0 * x2^2 +
    (902165/64512 : ℝ) * x0 * x2 * x3 +
    (353081/3612672 : ℝ) * x0 * x3^2 +
    (297095/2016 : ℝ) * x1^3 +
    (3216895/9408 : ℝ) * x1^2 * x2 +
    (1452895/112896 : ℝ) * x1^2 * x3 +
    (19428491/75264 : ℝ) * x1 * x2^2 +
    (548021/64512 : ℝ) * x1 * x2 * x3 +
    (210185/3612672 : ℝ) * x1 * x3^2 +
    (5037715/112896 : ℝ) * x2^3 +
    (725845/451584 : ℝ) * x2^2 * x3 +
    (33661/1806336 : ℝ) * x2 * x3^2 +
    (169/2408448 : ℝ) * x3^3
def gRootRRR (x0 x1 x2 x3 : ℝ) :=
    (-51259/126 : ℝ) * x0^3 +
    (-7823/4 : ℝ) * x0^2 * x1 +
    (-735237/784 : ℝ) * x0^2 * x2 +
    (783289/28224 : ℝ) * x0^2 * x3 +
    (-1562779/672 : ℝ) * x0 * x1^2 +
    (-15194401/9408 : ℝ) * x0 * x1 * x2 +
    (3364055/112896 : ℝ) * x0 * x1 * x3 +
    (-4131781/75264 : ℝ) * x0 * x2^2 +
    (579605/64512 : ℝ) * x0 * x2 * x3 +
    (353081/3612672 : ℝ) * x0 * x3^2 +
    (-1565689/2016 : ℝ) * x1^3 +
    (-6294593/9408 : ℝ) * x1^2 * x2 +
    (860191/112896 : ℝ) * x1^2 * x3 +
    (-1344373/75264 : ℝ) * x1 * x2^2 +
    (354485/64512 : ℝ) * x1 * x2 * x3 +
    (210185/3612672 : ℝ) * x1 * x3^2 +
    (5037715/112896 : ℝ) * x2^3 +
    (725845/451584 : ℝ) * x2^2 * x3 +
    (33661/1806336 : ℝ) * x2 * x3^2 +
    (169/2408448 : ℝ) * x3^3
theorem checkRootRRR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootRRR x0 x1 x2 x3 ∨ 0 ≤ gRootRRR x0 x1 x2 x3 := by
  left
  unfold fRootRRR
  positivity
theorem checkRootRR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootRR x0 x1 x2 x3 ∨ 0 ≤ gRootRR x0 x1 x2 x3 := by
  rcases le_total (1*x1) (1*x0) with cut | cut
  · have feq : fRootRR x0 x1 x2 x3 = fRootRRL (x0-1*(x1/1)) (x1/1) x2 x3 := by
      unfold fRootRR fRootRRL
      ring
    have geq : gRootRR x0 x1 x2 x3 = gRootRRL (x0-1*(x1/1)) (x1/1) x2 x3 := by
      unfold gRootRR gRootRRL
      ring
    rw [feq, geq]
    apply checkRootRRL <;> linarith
  · have feq : fRootRR x0 x1 x2 x3 = fRootRRR (x0/1) (x1-1*(x0/1)) x2 x3 := by
      unfold fRootRR fRootRRR
      ring
    have geq : gRootRR x0 x1 x2 x3 = gRootRRR (x0/1) (x1-1*(x0/1)) x2 x3 := by
      unfold gRootRR gRootRRR
      ring
    rw [feq, geq]
    apply checkRootRRR <;> linarith
theorem checkRootR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootR x0 x1 x2 x3 ∨ 0 ≤ gRootR x0 x1 x2 x3 := by
  rcases le_total (3*x2) (1*x1) with cut | cut
  · have feq : fRootR x0 x1 x2 x3 = fRootRL x0 (x1-3*(x2/1)) (x2/1) x3 := by
      unfold fRootR fRootRL
      ring
    have geq : gRootR x0 x1 x2 x3 = gRootRL x0 (x1-3*(x2/1)) (x2/1) x3 := by
      unfold gRootR gRootRL
      ring
    rw [feq, geq]
    apply checkRootRL <;> linarith
  · have feq : fRootR x0 x1 x2 x3 = fRootRR x0 (x1/3) (x2-1*(x1/3)) x3 := by
      unfold fRootR fRootRR
      ring
    have geq : gRootR x0 x1 x2 x3 = gRootRR x0 (x1/3) (x2-1*(x1/3)) x3 := by
      unfold gRootR gRootRR
      ring
    rw [feq, geq]
    apply checkRootRR <;> linarith
theorem checkRoot (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRoot x0 x1 x2 x3 ∨ 0 ≤ gRoot x0 x1 x2 x3 := by
  rcases le_total (4*x2) (1*x0) with cut | cut
  · have feq : fRoot x0 x1 x2 x3 = fRootL (x0-4*(x2/1)) x1 (x2/1) x3 := by
      unfold fRoot fRootL
      ring
    have geq : gRoot x0 x1 x2 x3 = gRootL (x0-4*(x2/1)) x1 (x2/1) x3 := by
      unfold gRoot gRootL
      ring
    rw [feq, geq]
    apply checkRootL <;> linarith
  · have feq : fRoot x0 x1 x2 x3 = fRootR (x0/4) x1 (x2-1*(x0/4)) x3 := by
      unfold fRoot fRootR
      ring
    have geq : gRoot x0 x1 x2 x3 = gRootR (x0/4) x1 (x2-1*(x0/4)) x3 := by
      unfold gRoot gRootR
      ring
    rw [feq, geq]
    apply checkRootR <;> linarith

end PriceProof

theorem edge : GaugeCurve.Edge := by
  intro x0 x1 x2 x3 h0 h1 h2 h3
  rw [← sub_pos, show
      GaugeCurve.bot x0 x1 x2 x3 * GaugeCurve.head (GaugeCurve.total x0 x1 x2 x3) x3 -
      GaugeCurve.top x0 x1 x2 x3 * GaugeCurve.base (GaugeCurve.total x0 x1 x2 x3) x3 =
      (4 : ℝ) * x0^4 +
    (20 : ℝ) * x0^3 * x1 +
    (16 : ℝ) * x0^3 * x2 +
    (1111/2 : ℝ) * x0^3 * x3 +
    (33 : ℝ) * x0^2 * x1^2 +
    (48 : ℝ) * x0^2 * x1 * x2 +
    (3983/2 : ℝ) * x0^2 * x1 * x3 +
    (16 : ℝ) * x0^2 * x2^2 +
    (1449 : ℝ) * x0^2 * x2 * x3 +
    (25584 : ℝ) * x0^2 * x3^2 +
    (20 : ℝ) * x0 * x1^3 +
    (36 : ℝ) * x0 * x1^2 * x2 +
    (2116 : ℝ) * x0 * x1^2 * x3 +
    (16 : ℝ) * x0 * x1 * x2^2 +
    (2749 : ℝ) * x0 * x1 * x2 * x3 +
    (57876 : ℝ) * x0 * x1 * x3^2 +
    (676 : ℝ) * x0 * x2^2 * x3 +
    (32916 : ℝ) * x0 * x2 * x3^2 +
    (392418 : ℝ) * x0 * x3^3 +
    (4 : ℝ) * x1^4 +
    (8 : ℝ) * x1^3 * x2 +
    (710 : ℝ) * x1^3 * x3 +
    (4 : ℝ) * x1^2 * x2^2 +
    (1334 : ℝ) * x1^2 * x2 * x3 +
    (31668 : ℝ) * x1^2 * x3^2 +
    (624 : ℝ) * x1 * x2^2 * x3 +
    (31668 : ℝ) * x1 * x2 * x3^2 +
    (392418 : ℝ) * x1 * x3^3 by
    unfold GaugeCurve.top GaugeCurve.bot GaugeCurve.head GaugeCurve.base
      GaugeCurve.total GaugeCurve.slope GaugeCurve.amp
    ring]
  positivity

theorem price : GaugeCurve.Price 12 := by
  intro h p z e hh hp hz he hf hg
  by_contra! bad
  let r := 1344*e-(25*h+44*p+44*z)
  have hr : 0≤r := by
    unfold GaugeCurve.total GaugeCurve.slope at bad
    unfold r
    linarith
  have ok := PriceProof.checkRoot h p z r hh hp hz hr
  have u : PriceProof.fRoot h p z r = PlaneLimit.cubic h p z e := by
    unfold PriceProof.fRoot r PlaneLimit.cubic
    ring
  have v : PriceProof.gRoot h p z r = Ratio.secondCost h p z e := by
    unfold PriceProof.gRoot r Ratio.secondCost PlaneLimit.cubic
    ring
  rw [u,v] at ok
  exact ok.elim (not_le.mpr hf) (not_le.mpr hg)

theorem sharpInteger : ∀ c : ℝ, c ≤ 11 → ¬ GaugeCurve.Price c := by
  intro c hc hm
  have f : PlaneLimit.cubic 3 0 1 (109/1232 : ℝ) < 0 := by norm_num [PlaneLimit.cubic]
  have g : Ratio.secondCost 3 0 1 (109/1232 : ℝ) < 0 := by norm_num [Ratio.secondCost,PlaneLimit.cubic]
  have t := hm 3 0 1 (109/1232 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f g
  norm_num [GaugeCurve.total,GaugeCurve.slope] at t
  linarith

theorem physical : ∀ (v : ScaleOrbit.Point) (a c : ℝ), LeadingFields.Periods v →
    0 ≤ c → 0 < Ceiling.energy v a c →
    (LeadingFields.Minimum (OddLattice.grid a) c v → Tradeoff.Result v a c) ∧
    (v.b=0 → LeadingFields.Slice (OddLattice.grid a) c v → Tradeoff.Result v a c) := by
  intro v a c hp hc he
  exact ⟨fun m => Tradeoff.fromSign edge price hp hc m he,
    fun b m => Tradeoff.fromSlice edge price hp hc b m he⟩

theorem constraints :
    (∀ x0 x1 x2 x3 : ℝ, 0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → 0 < x0+x1+x2+x3 → 0 < rawD x0 x1 x2 x3) ∧
    (rawN (2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) / rawD (2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) < rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ)) ∧
    (rawN (0 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) < rawN (0 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) / rawD (0 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ)) ∧
    (∀ s e : ℝ, secN s e = curveN (s+(48 : ℝ)*e) e ∧ secD s e = curveD (s+(48 : ℝ)*e) e) ∧
    (∀ s e : ℝ, rawN ((0 : ℝ)*s) ((0 : ℝ)*s) ((1/2 : ℝ)*s) e = secN s e ∧ rawD ((0 : ℝ)*s) ((0 : ℝ)*s) ((1/2 : ℝ)*s) e = secD s e ∧ (1 : ℝ)*((0 : ℝ)*s)+(2 : ℝ)*((0 : ℝ)*s)+(2 : ℝ)*((1/2 : ℝ)*s) = s) ∧
    (∀ s e : ℝ, 0≤s → 0≤e → 0<s+e → 0<secD s e) ∧
    (∀ s e : ℝ, 0≤s → 0≤e → 0<s+e → ∃ x0 x1 x2 : ℝ, 0 ≤ x0 ∧ 0 ≤ x1 ∧ 0 ≤ x2 ∧ ((1 : ℝ)*x0+(2 : ℝ)*x1+(2 : ℝ)*x2) = s ∧ rawN x0 x1 x2 e / rawD x0 x1 x2 e = secN s e / secD s e) ∧
    (∀ x0 x1 x2 x3 : ℝ, 0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → 0 < x0+x1+x2+x3 → rawN x0 x1 x2 x3 / rawD x0 x1 x2 x3 ≤ secN ((1 : ℝ)*x0+(2 : ℝ)*x1+(2 : ℝ)*x2) x3 / secD ((1 : ℝ)*x0+(2 : ℝ)*x1+(2 : ℝ)*x2) x3) ∧
    (∀ s e t f : ℝ, 0≤s → 0≤e → 0<s+e → 0≤t → 0≤f → 0<t+f → e*t ≤ s*f → secN s e / secD s e ≥ secN t f / secD t f) ∧
    (GaugeCurve.Edge) ∧
    (GaugeCurve.Price 12) ∧
    (∀ c : ℝ, c ≤ 11 → ¬ GaugeCurve.Price c) ∧
    (∀ (v : ScaleOrbit.Point) (a c : ℝ), LeadingFields.Periods v →
    0 ≤ c → 0 < Ceiling.energy v a c →
    (LeadingFields.Minimum (OddLattice.grid a) c v → Tradeoff.Result v a c) ∧
    (v.b=0 → LeadingFields.Slice (OddLattice.grid a) c v → Tradeoff.Result v a c)) :=
  ⟨den, excluded0, excluded1, formula, sectionEq, sectionPositive, attained, optimal, monotonicity, edge, price, sharpInteger, physical⟩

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
