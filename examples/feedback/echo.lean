-- Matrix projections and chosen portfolio bounds, or corrected echo bounds.
-- Python checks compilation, graph witnesses, portfolio coverage and time tails.
import PhysicsCAS.Feedback

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ b c d y z : ℝ, y = b*c+d*d-z → (5039/625 : ℝ) ≤ d → d ≤ (40313/5000 : ℝ) → (1083247/12800 : ℝ) ≤ y → y ≤ (1083503/12800 : ℝ) →
  ∀ m p : ℝ, (5390848856831/735306250000 : ℝ) ≤ m → m ≤ (5390995918081/735306250000 : ℝ) → (222760873275191/25657264090000 : ℝ) ≤ p → p ≤ (222766004728009/25657264090000 : ℝ) →
  ((7605/16 : ℝ) * m + (-2025/2 : ℝ) * d + (8595/16 : ℝ) * p) - (322575/1048576 : ℝ) ≤ z → z ≤ ((7605/16 : ℝ) * m + (-2025/2 : ℝ) * d + (8595/16 : ℝ) * p) + (322575/1048576 : ℝ) →
  (570130963347428567334637609/123639867921383833600000000 : ℝ) ≤ b*c ∧ b*c ≤ (699147680018753906020966359/123639867921383833600000000 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro b c d y z he dl dh yl yh m p ml mh pl ph zl zh
  have q := Feedback.quadratic (k := (-2025/2 : ℝ)) dl dh
  norm_num [min_def, max_def] at q
  rw [Feedback.echo he]
  constructor
  · linear_combination yl + zl + q.1 + (7605/16 : ℝ) * ml + (8595/16 : ℝ) * pl
  · linear_combination yh + zh + q.2 + (7605/16 : ℝ) * mh + (8595/16 : ℝ) * ph

def claim1 : Prop :=
  0 < (570130963347428567334637609/123639867921383833600000000 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

theorem constraints : (claim0 ∧ claim1) :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms Feedback.common
#print axioms Feedback.spectrum
#print axioms Feedback.rotate
#print axioms Feedback.echo
#print axioms Feedback.loop
#print axioms Feedback.stencil
#print axioms Feedback.quadratic
