-- Identities for reduced equations. The geometry and sampling algorithm are external.
-- Finite design uniqueness is included for complete systems of up to 16 unknowns.
import PhysicsCAS.Uplift

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ x : ℝ, 0 < x → 0 < Uplift.lapse (135/121 : ℝ) (210419/2916000 : ℝ) x → (210419/2916000 : ℝ) < (135/121 : ℝ)*x^4

private theorem check0 : claim0 := by
  unfold claim0
  intro x hx hp
  exact Uplift.threshold (by norm_num) (by norm_num) hx hp

def claim1 : Prop :=
  0 < (1/4 : ℝ) ∧ (1/4 : ℝ) < 1/2 ∧ 0 < Uplift.lapse (27/49 : ℝ) (539/23328 : ℝ) (1/4 : ℝ) ∧
    ∀ d : ℝ, 1 ≤ d → d*(3*(539/23328 : ℝ)) ≤ (d+2)*((27/49 : ℝ)*(1/4 : ℝ)^4) → False

private theorem check1 : claim1 := by
  unfold claim1
  refine ⟨by norm_num, by norm_num, by norm_num [Uplift.lapse], ?_⟩
  intro d hd h
  exact Uplift.exclude hd (by norm_num) (by norm_num) h

theorem constraints : claim0 ∧ claim1 :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms Uplift.dimension
#print axioms Uplift.gram
#print axioms Uplift.normBound
#print axioms Uplift.polar
#print axioms Uplift.cubic
#print axioms Uplift.gauge
#print axioms Uplift.single
#print axioms Uplift.freeze
#print axioms Uplift.cone
#print axioms Uplift.necessary
#print axioms Uplift.exclude
#print axioms Uplift.threshold
#print axioms Uplift.magnetic
