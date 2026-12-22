-- Certified thresholds for compiled responses. Candidate synthesis,
-- detector equalization and the search over portfolios are checked in Python.
import PhysicsCAS.Drive

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 z3 e : ℝ, 0 < (|z0| + |z1| + |z2| + |z3|) →
  (∃ x0 x1 x2 x3 : ℝ, x0*z0+x1*z1+x2*z2+x3*z3=0 ∧ |(0 : ℝ) - x0| ≤ e ∧ |(0 : ℝ) - x1| ≤ e ∧ |(2/3 : ℝ) - x2| ≤ e ∧ |(0 : ℝ) - x3| ≤ e) →
  (∃ x0 x1 x2 x3 : ℝ, x0*z0+x1*z1+x2*z2+x3*z3=0 ∧ |(9/256 : ℝ) - x0| ≤ e ∧ |(0 : ℝ) - x1| ≤ e ∧ |(4/9 : ℝ) - x2| ≤ e ∧ |(0 : ℝ) - x3| ≤ e) →
  (∃ x0 x1 x2 x3 : ℝ, x0*z0+x1*z1+x2*z2+x3*z3=0 ∧ |(21/2048 : ℝ) - x0| ≤ e ∧ |(9/256 : ℝ) - x1| ≤ e ∧ |(-13/288 : ℝ) - x2| ≤ e ∧ |(0 : ℝ) - x3| ≤ e) →
  (∃ x0 x1 x2 x3 : ℝ, x0*z0+x1*z1+x2*z2+x3*z3=0 ∧ |(-507/16384 : ℝ) - x0| ≤ e ∧ |(21/2048 : ℝ) - x1| ≤ e ∧ |(-121/2304 : ℝ) - x2| ≤ e ∧ |(9/256 : ℝ) - x3| ≤ e) →
  (∃ x0 x1 x2 x3 : ℝ, x0*z0+x1*z1+x2*z2+x3*z3=0 ∧ |(-759/131072 : ℝ) - x0| ≤ e ∧ |(-507/16384 : ℝ) - x1| ≤ e ∧ |(-169/18432 : ℝ) - x2| ≤ e ∧ |(21/2048 : ℝ) - x3| ≤ e) →
  (∃ x0 x1 x2 x3 : ℝ, x0*z0+x1*z1+x2*z2+x3*z3=0 ∧ |(10653/1048576 : ℝ) - x0| ≤ e ∧ |(-759/131072 : ℝ) - x1| ≤ e ∧ |(-253/147456 : ℝ) - x2| ≤ e ∧ |(-507/16384 : ℝ) - x3| ≤ e) →
  (528641262/72752425709 : ℝ) ≤ e

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 z3 e hn r1 r2 r3 r4 r5 r6
  have h1 : |(2/3 : ℝ) * z2| ≤ e * (|z0| + |z1| + |z2| + |z3|) := by
    obtain ⟨x0,x1,x2,x3,h,a,b,c,d⟩ := r1
    simpa only [zero_mul, zero_add, add_zero] using Drive.residual h a b c d
  have h2 : |(9/256 : ℝ) * z0 + (4/9 : ℝ) * z2| ≤ e * (|z0| + |z1| + |z2| + |z3|) := by
    obtain ⟨x0,x1,x2,x3,h,a,b,c,d⟩ := r2
    simpa only [zero_mul, zero_add, add_zero] using Drive.residual h a b c d
  have h3 : |(21/2048 : ℝ) * z0 + (9/256 : ℝ) * z1 + (-13/288 : ℝ) * z2| ≤ e * (|z0| + |z1| + |z2| + |z3|) := by
    obtain ⟨x0,x1,x2,x3,h,a,b,c,d⟩ := r3
    simpa only [zero_mul, zero_add, add_zero] using Drive.residual h a b c d
  have h4 : |(-507/16384 : ℝ) * z0 + (21/2048 : ℝ) * z1 + (-121/2304 : ℝ) * z2 + (9/256 : ℝ) * z3| ≤ e * (|z0| + |z1| + |z2| + |z3|) := by
    obtain ⟨x0,x1,x2,x3,h,a,b,c,d⟩ := r4
    simpa only [zero_mul, zero_add, add_zero] using Drive.residual h a b c d
  have h5 : |(-759/131072 : ℝ) * z0 + (-507/16384 : ℝ) * z1 + (-169/18432 : ℝ) * z2 + (21/2048 : ℝ) * z3| ≤ e * (|z0| + |z1| + |z2| + |z3|) := by
    obtain ⟨x0,x1,x2,x3,h,a,b,c,d⟩ := r5
    simpa only [zero_mul, zero_add, add_zero] using Drive.residual h a b c d
  have h6 : |(10653/1048576 : ℝ) * z0 + (-759/131072 : ℝ) * z1 + (-253/147456 : ℝ) * z2 + (-507/16384 : ℝ) * z3| ≤ e * (|z0| + |z1| + |z2| + |z3|) := by
    obtain ⟨x0,x1,x2,x3,h,a,b,c,d⟩ := r6
    simpa only [zero_mul, zero_add, add_zero] using Drive.residual h a b c d
  have c0 : |z0| ≤ (1280/27 : ℝ) * (e * (|z0| + |z1| + |z2| + |z3|)) := by
    apply abs_le.mpr
    constructor
    · linear_combination (512/27 : ℝ) * (abs_le.mp h1).2 + (256/9 : ℝ) * (abs_le.mp h2).1
    · linear_combination (512/27 : ℝ) * (abs_le.mp h1).1 + (256/9 : ℝ) * (abs_le.mp h2).2
  have c1 : |z1| ≤ (422612/11619 : ℝ) * (e * (|z0| + |z1| + |z2| + |z3|)) := by
    apply abs_le.mpr
    constructor
    · linear_combination (7892/11619 : ℝ) * (abs_le.mp h1).1 + (27136/3873 : ℝ) * (abs_le.mp h3).1 + (25088/3873 : ℝ) * (abs_le.mp h4).1 + (28672/1291 : ℝ) * (abs_le.mp h5).2
    · linear_combination (7892/11619 : ℝ) * (abs_le.mp h1).2 + (27136/3873 : ℝ) * (abs_le.mp h3).2 + (25088/3873 : ℝ) * (abs_le.mp h4).2 + (28672/1291 : ℝ) * (abs_le.mp h5).1
  have c2 : |z2| ≤ (3/2 : ℝ) * (e * (|z0| + |z1| + |z2| + |z3|)) := by
    apply abs_le.mpr
    constructor
    · linear_combination (3/2 : ℝ) * (abs_le.mp h1).1
    · linear_combination (3/2 : ℝ) * (abs_le.mp h1).2
  have c3 : |z3| ≤ (1190720/22749 : ℝ) * (e * (|z0| + |z1| + |z2| + |z3|)) := by
    apply abs_le.mpr
    constructor
    · linear_combination (147584/22749 : ℝ) * (abs_le.mp h1).2 + (73792/7583 : ℝ) * (abs_le.mp h2).1 + (129536/22749 : ℝ) * (abs_le.mp h5).1 + (692224/22749 : ℝ) * (abs_le.mp h6).2
    · linear_combination (147584/22749 : ℝ) * (abs_le.mp h1).1 + (73792/7583 : ℝ) * (abs_le.mp h2).2 + (129536/22749 : ℝ) * (abs_le.mp h5).2 + (692224/22749 : ℝ) * (abs_le.mp h6).1
  apply le_of_mul_le_mul_right _ hn
  linear_combination (528641262/72752425709 : ℝ) * c0 + (528641262/72752425709 : ℝ) * c1 + (528641262/72752425709 : ℝ) * c2 + (528641262/72752425709 : ℝ) * c3

theorem constraints : claim0 :=
  check0

end Generated
#print axioms Generated.constraints
#print axioms Drive.variation
#print axioms Drive.transverse
#print axioms Drive.residual
#print axioms Drive.schur
#print axioms Drive.swap
#print axioms Drive.two_choices
