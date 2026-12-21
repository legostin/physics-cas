import PhysicsCAS

namespace Exchange

/-- The inverse scale chart used for the linked response forecasts. -/
theorem chart (l h w t : ℝ) (ht : 0 < t) :
    (l ≤ w / t ∧ w / t ≤ h) ↔ (l * t ≤ w ∧ w ≤ h * t) :=
  and_congr (le_div_iff₀ ht) (div_le_iff₀ ht)

/-- With logarithmic derivatives given, the common scalar normalization
    cancels square roots. A regular field reversal is allowed. -/
theorem normalization (L S J c : ℝ) (hc : c ^ 2 = 2 / J) :
    (c * L) * (c * S) = 2 * L * S / J := by
  rw [show c * L * (c * S) = c ^ 2 * L * S by ring, hc]
  ring

/-- Under a scalar coordinate change with derivative a and an additive
    shift u of the log mass slope from a metric rescaling. -/
theorem invariant (L M B J a u : ℝ) (ha : a ≠ 0) (hJ : 0 < J) :
    2 * (a * L) * ((a * M + u) - (a * B + 2 * u) / 2) / (a ^ 2 * J) =
    2 * L * (M - B / 2) / J := by
  field_simp
  ring

/-- Two synthetic sources with independent signed amplitudes and a shared
    two-channel direction. Their boxes first admit a common fit at 1/2. -/
theorem threshold (e : ℝ) :
    (∃ a b x y : ℝ,
      (1 - e ≤ a * x ∧ a * x ≤ 1 + e) ∧ (-e ≤ a * y ∧ a * y ≤ e) ∧
      (-e ≤ b * x ∧ b * x ≤ e) ∧ (1 - e ≤ b * y ∧ b * y ≤ 1 + e)) ↔
    1 / 2 ≤ e := by
  constructor
  · rintro ⟨a, b, x, y, ⟨hx, _⟩, ⟨hy₁, hy₂⟩, ⟨hx₁, hx₂⟩, hy, _⟩
    by_contra! he'
    have hp : 0 ≤ 1 - e := by linarith
    have lower := mul_le_mul hx hy hp (hp.trans hx)
    have upper : a * y * (b * x) ≤ e * e := by
      have h₁ := mul_nonneg (sub_nonneg.mpr hy₂) (by linarith : 0 ≤ e + b * x)
      have h₂ := mul_nonneg (sub_nonneg.mpr hx₂) (by linarith : 0 ≤ e + a * y)
      linarith
    rw [show a * y * (b * x) = a * x * (b * y) by ring] at upper
    linarith
  · intro h
    refine ⟨1, 1, 1/2, 1/2, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

end Exchange
#print axioms Exchange.chart
#print axioms Exchange.normalization
#print axioms Exchange.invariant
#print axioms Exchange.threshold
