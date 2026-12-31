-- Upper witnesses and sharpness apply only to the strict polynomial tests.
import PhysicsCAS.Ratio

noncomputable section
namespace Generated
set_option maxHeartbeats 13000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

def rawF (x0 x1 x2 : ℝ) :=
    (-1 : ℝ) * x0 * x1 +
    (1 : ℝ) * x2^2

def rawG (x0 x1 x2 : ℝ) :=
    (-1 : ℝ) * x0 * x1 +
    (1 : ℝ) * x2^2

def Holds (n : ℝ) : Prop := ∀ x0 x1 e : ℝ,
  0 ≤ x0 → 0 ≤ x1 → 0 < e → rawF x0 x1 e < 0 → rawG x0 x1 e < 0 →
  n*e < (0 : ℝ)*e + ((2 : ℝ)*x0 + (19 : ℝ)*x1)

def fRoot (x0 x1 x2 : ℝ) :=
    (62500/2374681 : ℝ) * x0^2 +
    (-1187181/2374681 : ℝ) * x0 * x1 +
    (62500/2374681 : ℝ) * x0 * x2 +
    (5640625/2374681 : ℝ) * x1^2 +
    (593750/2374681 : ℝ) * x1 * x2 +
    (15625/2374681 : ℝ) * x2^2

def gRoot (x0 x1 x2 : ℝ) :=
    (62500/2374681 : ℝ) * x0^2 +
    (-1187181/2374681 : ℝ) * x0 * x1 +
    (62500/2374681 : ℝ) * x0 * x2 +
    (5640625/2374681 : ℝ) * x1^2 +
    (593750/2374681 : ℝ) * x1 * x2 +
    (15625/2374681 : ℝ) * x2^2

def fRootL (x0 x1 x2 : ℝ) :=
    (62500/2374681 : ℝ) * x0^2 +
    (62500/2374681 : ℝ) * x0 * x2 +
    (19937500 : ℝ) * x1^2 +
    (62500 : ℝ) * x1 * x2 +
    (15625/2374681 : ℝ) * x2^2

def gRootL (x0 x1 x2 : ℝ) :=
    (62500/2374681 : ℝ) * x0^2 +
    (62500/2374681 : ℝ) * x0 * x2 +
    (19937500 : ℝ) * x1^2 +
    (62500 : ℝ) * x1 * x2 +
    (15625/2374681 : ℝ) * x2^2

theorem checkRootL (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) :
    0 ≤ fRootL x0 x1 x2 ∨ 0 ≤ gRootL x0 x1 x2 := by
  left
  unfold fRootL
  positivity

def fRootR (x0 x1 x2 : ℝ) :=
    (19937500 : ℝ) * x0^2 +
    (319 : ℝ) * x0 * x1 +
    (62500 : ℝ) * x0 * x2 +
    (5640625/2374681 : ℝ) * x1^2 +
    (593750/2374681 : ℝ) * x1 * x2 +
    (15625/2374681 : ℝ) * x2^2

def gRootR (x0 x1 x2 : ℝ) :=
    (19937500 : ℝ) * x0^2 +
    (319 : ℝ) * x0 * x1 +
    (62500 : ℝ) * x0 * x2 +
    (5640625/2374681 : ℝ) * x1^2 +
    (593750/2374681 : ℝ) * x1 * x2 +
    (15625/2374681 : ℝ) * x2^2

theorem checkRootR (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) :
    0 ≤ fRootR x0 x1 x2 ∨ 0 ≤ gRootR x0 x1 x2 := by
  left
  unfold fRootR
  positivity

theorem checkRoot (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) :
    0 ≤ fRoot x0 x1 x2 ∨ 0 ≤ gRoot x0 x1 x2 := by
  rcases le_total (1187181*x1) (125000*x0) with cut | cut
  · have feq : fRoot x0 x1 x2 = fRootL (x0-1187181*(x1/125000)) (x1/125000) x2 := by
      unfold fRoot fRootL
      ring
    have geq : gRoot x0 x1 x2 = gRootL (x0-1187181*(x1/125000)) (x1/125000) x2 := by
      unfold gRoot gRootL
      ring
    rw [feq, geq]
    apply checkRootL <;> linarith
  · have feq : fRoot x0 x1 x2 = fRootR (x0/1187181) (x1-125000*(x0/1187181)) x2 := by
      unfold fRoot fRootR
      ring
    have geq : gRoot x0 x1 x2 = gRootR (x0/1187181) (x1-125000*(x0/1187181)) x2 := by
      unfold gRoot gRootR
      ring
    rw [feq, geq]
    apply checkRootR <;> linarith

theorem lower : Holds (1541/125 : ℝ) := by
  intro x0 x1 e h0 h1 he hf hg
  by_contra! bad
  let r := (1541/125 : ℝ)*e-((0 : ℝ)*e+((2 : ℝ)*x0 + (19 : ℝ)*x1))
  have hr : 0 ≤ r := by unfold r; linarith
  have ok := checkRoot x0 x1 r h0 h1 hr
  have feq : fRoot x0 x1 r = rawF x0 x1 e := by
    unfold fRoot r rawF
    ring
  have geq : gRoot x0 x1 r = rawG x0 x1 e := by
    unfold gRoot r rawG
    ring
  rw [feq,geq] at ok
  exact ok.elim (not_le.mpr hf) (not_le.mpr hg)

theorem upper : ¬ Holds (12329/1000 : ℝ) := by
  intro hm
  have hf : rawF (76004241 : ℝ) (8000000 : ℝ) (24658000 : ℝ) < 0 := by norm_num [rawF]
  have hg : rawG (76004241 : ℝ) (8000000 : ℝ) (24658000 : ℝ) < 0 := by norm_num [rawG]
  have bad := hm (76004241 : ℝ) (8000000 : ℝ) (24658000 : ℝ) (by norm_num) (by norm_num) (by norm_num) hf hg
  norm_num at bad

theorem constraints :
    (Holds (1541/125 : ℝ)) ∧
    (¬ Holds (12329/1000 : ℝ)) :=
  ⟨lower, upper⟩

end Generated

#print axioms Generated.constraints
#print axioms PlaneContraction.square
#print axioms PlaneContraction.derivs
#print axioms PlaneContraction.volEq
#print axioms PlaneContraction.blockEq
#print axioms PlaneContraction.periods
#print axioms PlaneContraction.compareBlock
#print axioms PlaneContraction.sumBound
#print axioms PlaneContraction.commute
#print axioms PlaneContraction.energy
#print axioms PlaneContraction.shiftEnergy
#print axioms PlaneContraction.majorant
#print axioms PlaneContraction.zero
#print axioms PlaneContraction.derivative
#print axioms PlaneContraction.tangent
#print axioms PlaneContraction.complete
#print axioms PlaneContraction.discriminant
#print axioms PlaneContraction.matrix
#print axioms PlaneContraction.identity
#print axioms PlaneContraction.restriction
#print axioms PlaneContraction.sum_eq
#print axioms PlaneContraction.small
#print axioms PlaneContraction.coupled
#print axioms PlaneContraction.variation
#print axioms PlaneContraction.compare
#print axioms PlaneContraction.stress
#print axioms PlaneContraction.secondBound
#print axioms PlaneContraction.strict
#print axioms PlaneContraction.paired
#print axioms PlaneContraction.sliceState
#print axioms PlaneLimit.condition
#print axioms PlaneLimit.result
#print axioms PlaneLimit.restricted
#print axioms PlaneLimit.fromSlice
#print axioms PlaneLimit.fromSign
#print axioms Ratio.lower
#print axioms Ratio.both
#print axioms Ratio.reduced
#print axioms Ratio.fromSlice
#print axioms Ratio.fromSign
#print axioms Ratio.monotone
#print axioms Ratio.pathOutside
