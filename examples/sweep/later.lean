-- Uniform lower bounds from aggregated contrasts. Clock preprocessing, prices,
-- regressions and evaluations of held measurements are external.
import PhysicsCAS.Sweep

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (1 : ℝ) (0 : ℝ) (0 : ℝ) (4 : ℝ) (1 : ℝ) ∧
      SweepLaw.Cut a b k (1 : ℝ) (0 : ℝ) (0 : ℝ) (4 : ℝ) (1 : ℝ) ∧
      SweepLaw.Cut a b k (0 : ℝ) (1 : ℝ) (0 : ℝ) (3 : ℝ) (1 : ℝ) ∧
      SweepLaw.Cut a b k (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ)) →
      (0 : ℝ) ≤ k

private theorem check0 : claim0 := by
  unfold claim0
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim1 : Prop :=
  (0 : ℝ) ≤ (0 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

theorem constraints : (claim0 ∧ claim1) :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms SweepLaw.response
#print axioms SweepLaw.sides
#print axioms SweepLaw.combine
#print axioms SweepLaw.cancel
#print axioms SweepLaw.certified
#print axioms SweepLaw.signs
#print axioms SweepLaw.locked
