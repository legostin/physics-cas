-- Refutations of compiled log inequalities by exact products.
-- The input translation, sign coverage and compatible fits are external.
import PhysicsCAS.Optics
set_option exponentiation.threshold 4096

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

private theorem rule0 (c0 : ℚ) (gap : c0 < 1) :
    ∀ z0 z1 z2 z3 : ℝ, Optics.Bound ((0 : ℝ)) c0 →
    False := by
  intro z0 z1 z2 z3 h0
  exact Optics.impossible h0 (by ring) gap

def claim0 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, Optics.Bound ((0 : ℝ)) (200200000000000000000000/200200000000000000000003) →
  False

private theorem check0 : claim0 := by
  unfold claim0
  exact rule0 (200200000000000000000000/200200000000000000000003) (by norm_num)

private theorem rule1 (c0 : ℚ) (gap : c0 < 1) :
    ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((0 : ℝ)) c0 →
    False := by
  intro z0 z1 z2 z3 z4 h0
  exact Optics.impossible h0 (by ring) gap

def claim1 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((0 : ℝ)) (200200000000000000000000/200200000000000000000003) →
  False

private theorem check1 : claim1 := by
  unfold claim1
  exact rule1 (200200000000000000000000/200200000000000000000003) (by norm_num)

theorem constraints : (claim0 ∧ claim1) :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms Optics.axial
#print axioms Optics.reduce
#print axioms Optics.realize
#print axioms Optics.reflect
#print axioms Optics.paired
#print axioms Optics.gap
#print axioms Optics.exponents
#print axioms Optics.rigidity
#print axioms Optics.Bound.join
#print axioms Optics.Bound.repeatRow
#print axioms Optics.impossible
