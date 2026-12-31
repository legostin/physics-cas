-- Upper witnesses and sharpness apply only to the strict polynomial tests.
import PhysicsCAS.Ratio

noncomputable section
namespace Generated
set_option maxHeartbeats 13000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

def rawF (x0 x1 x2 : ℝ) :=
    (-1 : ℝ) * x0 +
    (1 : ℝ) * x2

def rawG (x0 x1 x2 : ℝ) :=
    (-1 : ℝ) * x1 +
    (1 : ℝ) * x2

def Holds (n : ℝ) : Prop := ∀ x0 x1 e : ℝ,
  0 ≤ x0 → 0 ≤ x1 → 0 < e → rawF x0 x1 e < 0 → rawG x0 x1 e < 0 →
  n*e < (-2 : ℝ)*e + ((3 : ℝ)*x0 + (2 : ℝ)*x1)

def fRoot (x0 x1 x2 : ℝ) :=
    (-2/5 : ℝ) * x0 +
    (2/5 : ℝ) * x1 +
    (1/5 : ℝ) * x2

def gRoot (x0 x1 x2 : ℝ) :=
    (3/5 : ℝ) * x0 +
    (-3/5 : ℝ) * x1 +
    (1/5 : ℝ) * x2

theorem checkRoot (x0 x1 x2 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) :
    0 ≤ fRoot x0 x1 x2 ∨ 0 ≤ gRoot x0 x1 x2 := by
  have pos : 0 ≤ (3/5 : ℝ)*fRoot x0 x1 x2+(2/5 : ℝ)*gRoot x0 x1 x2 := by
    rw [show (3/5 : ℝ)*fRoot x0 x1 x2+(2/5 : ℝ)*gRoot x0 x1 x2 = (1/5 : ℝ) * x2 by
      unfold fRoot gRoot
      ring]
    positivity
  by_contra! bad
  linarith

theorem lower : Holds (3 : ℝ) := by
  intro x0 x1 e h0 h1 he hf hg
  by_contra! bad
  let r := (3 : ℝ)*e-((-2 : ℝ)*e+((3 : ℝ)*x0 + (2 : ℝ)*x1))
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

theorem sharp : ∀ m : ℝ, (3 : ℝ)<m → ¬ Holds m := by
  intro m gt hm
  let t := (m-(3 : ℝ))/((3 : ℝ)-(-2 : ℝ))
  have ht : 0<t := div_pos (sub_pos.mpr gt) (by norm_num)
  have hf : rawF (1*(1+t)) (1*(1+t)) (1 : ℝ) < 0 := by
    rw [show rawF (1*(1+t)) (1*(1+t)) (1 : ℝ) = -((1 : ℝ)*t^1) by
      unfold rawF
      ring]
    exact neg_neg_of_pos (by positivity)
  have hg : rawG (1*(1+t)) (1*(1+t)) (1 : ℝ) < 0 := by
    rw [show rawG (1*(1+t)) (1*(1+t)) (1 : ℝ) = -((1 : ℝ)*t^1) by
      unfold rawG
      ring]
    exact neg_neg_of_pos (by positivity)
  have bad := hm (1*(1+t)) (1*(1+t)) (1 : ℝ) (by positivity) (by positivity) (by positivity) hf hg
  unfold t at bad
  linarith

theorem upper : ¬ Holds (31/10 : ℝ) := by
  intro hm
  have hf : rawF (1 : ℝ) (1 : ℝ) (50/51 : ℝ) < 0 := by norm_num [rawF]
  have hg : rawG (1 : ℝ) (1 : ℝ) (50/51 : ℝ) < 0 := by norm_num [rawG]
  have bad := hm (1 : ℝ) (1 : ℝ) (50/51 : ℝ) (by norm_num) (by norm_num) (by norm_num) hf hg
  norm_num at bad

theorem constraints :
    (Holds (3 : ℝ)) ∧
    (∀ m : ℝ, (3 : ℝ)<m → ¬ Holds m) ∧
    (¬ Holds (31/10 : ℝ)) :=
  ⟨lower, sharp, upper⟩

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
