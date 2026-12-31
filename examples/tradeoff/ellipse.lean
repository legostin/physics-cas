-- Exact conditional optimum if present. Failed allocations apply only to the sampled weights.
import PhysicsCAS.Tradeoff

noncomputable section
namespace Generated
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

def rawN (x0 x1 x2 : ℝ) := (4 : ℝ) * x0 * x1

def rawD (x0 x1 x2 : ℝ) := (1 : ℝ) * x0^2 +
    (-1 : ℝ) * x0 * x1 +
    (1 : ℝ) * x1^2 +
    (1 : ℝ) * x2^2

def fDen (x0 x1 x2 : ℝ) :=
    (1 : ℝ) * x0^2 +
    (-1 : ℝ) * x0 * x1 +
    (1 : ℝ) * x1^2 +
    (1 : ℝ) * x2^2

def fDenL (x0 x1 x2 : ℝ) :=
    (1 : ℝ) * x0^2 +
    (1 : ℝ) * x0 * x1 +
    (1 : ℝ) * x1^2 +
    (1 : ℝ) * x2^2

theorem proofDenL (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hn : 0 < x0+x1+x2) :
    0 < fDenL x0 x1 x2 := by
  unfold fDenL
  have nz : 0 < x0 ∨ 0 < x1 ∨ 0 < x2 := by
    by_contra! h
    linarith
  have hp : 0 < (1 : ℝ) * x0^2 +
    (1 : ℝ) * x1^2 +
    (1 : ℝ) * x2^2 := by
    rcases nz with h | h | h <;> positivity
  have hq : 0 ≤ (1 : ℝ) * x0 * x1 := by positivity
  convert add_pos_of_pos_of_nonneg hp hq using 1
  ring

def fDenR (x0 x1 x2 : ℝ) :=
    (1 : ℝ) * x0^2 +
    (1 : ℝ) * x0 * x1 +
    (1 : ℝ) * x1^2 +
    (1 : ℝ) * x2^2

theorem proofDenR (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hn : 0 < x0+x1+x2) :
    0 < fDenR x0 x1 x2 := by
  unfold fDenR
  have nz : 0 < x0 ∨ 0 < x1 ∨ 0 < x2 := by
    by_contra! h
    linarith
  have hp : 0 < (1 : ℝ) * x0^2 +
    (1 : ℝ) * x1^2 +
    (1 : ℝ) * x2^2 := by
    rcases nz with h | h | h <;> positivity
  have hq : 0 ≤ (1 : ℝ) * x0 * x1 := by positivity
  convert add_pos_of_pos_of_nonneg hp hq using 1
  ring

theorem proofDen (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (hn : 0 < x0+x1+x2) :
    0 < fDen x0 x1 x2 := by
  rcases le_total (1*x1) (1*x0) with cut | cut
  · have e : fDen x0 x1 x2 = fDenL (x0 - 1*(x1/1)) (x1/1) x2 := by
      unfold fDen fDenL
      ring
    rw [e]
    apply proofDenL <;> linarith
  · have e : fDen x0 x1 x2 = fDenR (x0/1) (x1 - 1*(x0/1)) x2 := by
      unfold fDen fDenR
      ring
    rw [e]
    apply proofDenR <;> linarith

theorem den : ∀ x0 x1 x2 : ℝ, 0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 < x0+x1+x2 → 0 < rawD x0 x1 x2 := by
  exact proofDen

theorem excluded0 : rawN (2 : ℝ) (0 : ℝ) (1 : ℝ) / rawD (2 : ℝ) (0 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) := by
  norm_num [rawN,rawD]

theorem excluded1 : rawN (0 : ℝ) (2 : ℝ) (1 : ℝ) / rawD (0 : ℝ) (2 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ) := by
  norm_num [rawN,rawD]

def secN (x0 x1 : ℝ) := (1 : ℝ) * x0^2

def secD (x0 x1 : ℝ) := (1/4 : ℝ) * x0^2 +
    (1 : ℝ) * x1^2

def curveN (d e : ℝ) := (1 : ℝ)*d^2*e^0 + (-2 : ℝ)*d^1*e^1 + (1 : ℝ)*d^0*e^2

def curveD (d e : ℝ) := (1/4 : ℝ)*d^2*e^0 + (-1/2 : ℝ)*d^1*e^1 + (5/4 : ℝ)*d^0*e^2

theorem formula : ∀ s e : ℝ, secN s e = curveN (s+(1 : ℝ)*e) e ∧ secD s e = curveD (s+(1 : ℝ)*e) e := by
  intro s e
  constructor
  · unfold secN curveN; ring
  · unfold secD curveD; ring

theorem sectionEq : ∀ s e : ℝ, rawN ((1/2 : ℝ)*s) ((1/2 : ℝ)*s) e = secN s e ∧ rawD ((1/2 : ℝ)*s) ((1/2 : ℝ)*s) e = secD s e ∧ (1 : ℝ)*((1/2 : ℝ)*s)+(1 : ℝ)*((1/2 : ℝ)*s) = s := by
  intro s e
  unfold rawN rawD secN secD
  refine ⟨?_,?_,?_⟩ <;> ring

theorem sectionPositive : ∀ s e : ℝ, 0≤s → 0≤e → 0<s+e → 0<secD s e := by
  intro s e hs he h
  rw [←(sectionEq s e).2.1]
  apply den ((1/2 : ℝ)*s) ((1/2 : ℝ)*s) e (by positivity) (by positivity) (by positivity)
  linarith

theorem attained : ∀ s e : ℝ, 0≤s → 0≤e → 0<s+e → ∃ x0 x1 : ℝ, 0 ≤ x0 ∧ 0 ≤ x1 ∧ ((1 : ℝ)*x0+(1 : ℝ)*x1) = s ∧ rawN x0 x1 e / rawD x0 x1 e = secN s e / secD s e := by
  intro s e hs he hn
  refine ⟨((1/2 : ℝ)*s), ((1/2 : ℝ)*s), by positivity, by positivity, ?_, ?_⟩
  · exact (sectionEq s e).2.2
  · rw [(sectionEq s e).1,(sectionEq s e).2.1]

def fGap (x0 x1 x2 : ℝ) :=
    (1 : ℝ) * x0^4 +
    (-2 : ℝ) * x0^2 * x1^2 +
    (1 : ℝ) * x0^2 * x2^2 +
    (-2 : ℝ) * x0 * x1 * x2^2 +
    (1 : ℝ) * x1^4 +
    (1 : ℝ) * x1^2 * x2^2

def fGapL (x0 x1 x2 : ℝ) :=
    (1 : ℝ) * x0^4 +
    (4 : ℝ) * x0^3 * x1 +
    (4 : ℝ) * x0^2 * x1^2 +
    (1 : ℝ) * x0^2 * x2^2

theorem proofGapL (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) :
    0 ≤ fGapL x0 x1 x2 := by
  unfold fGapL
  positivity

def fGapR (x0 x1 x2 : ℝ) :=
    (4 : ℝ) * x0^2 * x1^2 +
    (4 : ℝ) * x0 * x1^3 +
    (1 : ℝ) * x1^4 +
    (1 : ℝ) * x1^2 * x2^2

theorem proofGapR (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) :
    0 ≤ fGapR x0 x1 x2 := by
  unfold fGapR
  positivity

theorem proofGap (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) :
    0 ≤ fGap x0 x1 x2 := by
  rcases le_total (1*x1) (1*x0) with cut | cut
  · have e : fGap x0 x1 x2 = fGapL (x0 - 1*(x1/1)) (x1/1) x2 := by
      unfold fGap fGapL
      ring
    rw [e]
    apply proofGapL <;> linarith
  · have e : fGap x0 x1 x2 = fGapR (x0/1) (x1 - 1*(x0/1)) x2 := by
      unfold fGap fGapR
      ring
    rw [e]
    apply proofGapR <;> linarith

theorem optimal : ∀ x0 x1 x2 : ℝ, 0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 < x0+x1+x2 → rawN x0 x1 x2 / rawD x0 x1 x2 ≤ secN ((1 : ℝ)*x0+(1 : ℝ)*x1) x2 / secD ((1 : ℝ)*x0+(1 : ℝ)*x1) x2 := by
  intro x0 x1 x2 h0 h1 h2 hn
  have dx := den x0 x1 x2 h0 h1 h2 hn
  have ds := sectionPositive ((1 : ℝ)*x0+(1 : ℝ)*x1) x2 (by positivity) h2 (by linarith)
  have ok := proofGap x0 x1 x2 h0 h1 h2
  rw [div_le_div_iff₀ dx ds]
  unfold rawN secD secN rawD
  unfold fGap at ok
  linear_combination ok

def fSlope (x0 x1 x2 x3 : ℝ) :=
    (1 : ℝ) * x0 * x3 +
    (1 : ℝ) * x1 * x2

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
    (∀ x0 x1 x2 : ℝ, 0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 < x0+x1+x2 → 0 < rawD x0 x1 x2) ∧
    (rawN (2 : ℝ) (0 : ℝ) (1 : ℝ) / rawD (2 : ℝ) (0 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ)) ∧
    (rawN (0 : ℝ) (2 : ℝ) (1 : ℝ) / rawD (0 : ℝ) (2 : ℝ) (1 : ℝ) < rawN (1 : ℝ) (1 : ℝ) (1 : ℝ) / rawD (1 : ℝ) (1 : ℝ) (1 : ℝ)) ∧
    (∀ s e : ℝ, secN s e = curveN (s+(1 : ℝ)*e) e ∧ secD s e = curveD (s+(1 : ℝ)*e) e) ∧
    (∀ s e : ℝ, rawN ((1/2 : ℝ)*s) ((1/2 : ℝ)*s) e = secN s e ∧ rawD ((1/2 : ℝ)*s) ((1/2 : ℝ)*s) e = secD s e ∧ (1 : ℝ)*((1/2 : ℝ)*s)+(1 : ℝ)*((1/2 : ℝ)*s) = s) ∧
    (∀ s e : ℝ, 0≤s → 0≤e → 0<s+e → 0<secD s e) ∧
    (∀ s e : ℝ, 0≤s → 0≤e → 0<s+e → ∃ x0 x1 : ℝ, 0 ≤ x0 ∧ 0 ≤ x1 ∧ ((1 : ℝ)*x0+(1 : ℝ)*x1) = s ∧ rawN x0 x1 e / rawD x0 x1 e = secN s e / secD s e) ∧
    (∀ x0 x1 x2 : ℝ, 0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 < x0+x1+x2 → rawN x0 x1 x2 / rawD x0 x1 x2 ≤ secN ((1 : ℝ)*x0+(1 : ℝ)*x1) x2 / secD ((1 : ℝ)*x0+(1 : ℝ)*x1) x2) ∧
    (∀ s e t f : ℝ, 0≤s → 0≤e → 0<s+e → 0≤t → 0≤f → 0<t+f → e*t ≤ s*f → secN s e / secD s e ≥ secN t f / secD t f) :=
  ⟨den, excluded0, excluded1, formula, sectionEq, sectionPositive, attained, optimal, monotonicity⟩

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
