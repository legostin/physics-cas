module

public import PhysicsCAS.Universal

/-! Universal coefficients across different parameterizations. -/
@[expose] public section
noncomputable section
namespace Bridge

/-- Smallest fractional expansion of two conflicting positive endpoints. -/
theorem minimax {l h ε : ℝ} (hl : 0 < l) (hh : 0 < h) :
    (∃ c : ℝ, (1-ε)*l ≤ c ∧ c ≤ (1+ε)*h) ↔ (l-h)/(l+h) ≤ ε := by
  rw [div_le_iff₀ (add_pos hl hh)]
  constructor
  · rintro ⟨c, a, b⟩
    linarith
  · intro h
    exact ⟨_, le_rfl, by linarith⟩

/-- The coefficient at first contact. -/
theorem contact {l h : ℝ} (hl : 0 < l) (hh : 0 < h) :
    (1-(l-h)/(l+h))*l = 2*l*h/(l+h) ∧
    (1+(l-h)/(l+h))*h = 2*l*h/(l+h) := by
  have hp := add_pos hl hh
  constructor <;> field_simp <;> ring

/-- A prefix of sorted lower endpoints can only lower the optimal upper
    envelope when the current choice is substituted for its best member. -/
theorem dominance {l h a b ε : ℝ} (hε : 0 ≤ ε) (le : l ≤ a) (ge : b ≤ h)
    (ok : a ≤ (1+ε)*b) : l ≤ (1+ε)*h :=
  le.trans (ok.trans (mul_le_mul_of_nonneg_left ge (by linarith)))

theorem superposition {x g e c : ℝ} :
    c*x*g+c*x*e = c*x*(g+e) := by ring

/-- Relative two-body acceleration after removing the common radial factor. -/
theorem relative {G K M m Q q : ℝ} (hM : M ≠ 0) (hm : m ≠ 0) :
    G*m+G*M-K*Q*q/M-K*Q*q/m =
      (G*M*m-K*Q*q)*(1/M+1/m) := by
  field_simp
  ring

theorem cancellation {G K M m Q q : ℝ} (hM : 0 < M) (hm : 0 < m) :
    G*m+G*M-K*Q*q/M-K*Q*q/m = 0 ↔ G*M*m = K*Q*q := by
  rw [relative hM.ne' hm.ne', mul_eq_zero, or_iff_left
    (show 1/M+1/m ≠ 0 from (by positivity : 0 < 1/M+1/m).ne'), sub_eq_zero]

theorem reduced {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    1/(1/m+1/M) = m*M/(m+M) := by
  have h : 0 < 1/m+1/M := by positivity
  have h' := add_pos hm hM
  field_simp
  ring

/-- The exact error of truncating the normalized response at first order. -/
theorem correction {z : ℝ} (hz : 0 ≤ z) :
    1/(1+z) - (1-z) = z^2/(1+z) := by
  have h : 0 < 1+z := by positivity
  field_simp
  ring

/-- A two-by-two minor rules out every positive separated response
    below this ratio, even when both factors are completely free. -/
theorem rectangle {x y p q R a b c d : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 ≤ d)
    (h₁ : x*p ≤ R*a) (h₂ : b ≤ y*p) (h₃ : y*q ≤ R*c) (h₄ : d ≤ x*q) :
    b*d/(a*c) ≤ R^2 := by
  rw [div_le_iff₀ (mul_pos ha hc)]
  calc
    b*d ≤ y*p*(x*q) := mul_le_mul h₂ h₄ hd (mul_nonneg hy hp)
    _ = x*p*(y*q) := by ring
    _ ≤ R*a*(R*c) := mul_le_mul h₁ h₃ (mul_nonneg hy hq) ((mul_nonneg hx hp).trans h₁)
    _ = R^2*(a*c) := by ring

end Bridge
