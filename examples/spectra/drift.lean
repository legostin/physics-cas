-- Exact claims about the compiled inequalities over real coefficients.
-- Physical assumptions, the data and construction of the matrix are external.
import PhysicsCAS
import PhysicsCAS.Spectra

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ (s p : Finset ℕ) (m w : ℕ → ℝ) (v d : ℝ),
  (∀ i ∈ s, 0 ≤ m i) → (∀ i ∈ s, 0 ≤ w i) → p ⊆ s →
  (∀ i ∈ p, m i ≤ (1/2 : ℝ) ∨ (3/2 : ℝ) ≤ m i) →
  d ≤ Spectra.gap (1 : ℝ) (1 : ℝ) (3/2 : ℝ) (3 : ℝ) (1/2 : ℝ) → d ≤ Spectra.gap (1 : ℝ) (1 : ℝ) (3/2 : ℝ) (3 : ℝ) (3/2 : ℝ) →
  d * (∑ i ∈ p, w i) ≤
    (Spectra.reading s m w v (1 : ℝ) (1 : ℝ) (1 : ℝ) - Spectra.reading s m w v (1 : ℝ) (1 : ℝ) (3/2 : ℝ)) / Spectra.width (1 : ℝ) (1 : ℝ) (3/2 : ℝ) -
    (Spectra.reading s m w v (1 : ℝ) (1 : ℝ) (1 : ℝ) - Spectra.reading s m w v (1 : ℝ) (1 : ℝ) (3 : ℝ)) / Spectra.width (1 : ℝ) (1 : ℝ) (3 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro s p m w v d hm hw sub off hl hu
  exact Spectra.tail_bound (M:=(1 : ℝ)) (a:=(1 : ℝ)) (b:=(3/2 : ℝ)) (c:=(3 : ℝ)) s m w v
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm hw p sub
    (1/2 : ℝ) (3/2 : ℝ) d (by norm_num) (by norm_num) off hl hu

theorem constraints : claim0 :=
  check0

end Generated
#print axioms Generated.constraints
