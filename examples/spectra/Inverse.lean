import PhysicsCAS

namespace Portal

/-- Coefficient of n*n after clearing both denominators in the static response. -/
noncomputable def residual (a b y z : ℝ) :=
  (z+1)*((z+4)*y^2-2*b*y/5+(z+a)/25)-((z+a)*(z+4)-b^2)/9

/-- A necessity proof using only positive squared momenta. -/
theorem classify (a b y k : ℝ) :
    (∀ z : ℝ, 0 < z →
      (z+1)*(z+4)*k^2 = 0 ∧ (z+1)*k*((z+4)*y-b/5) = 0 ∧ residual a b y z = 0) ↔
    (k = 0 ∧ a = 43/16 ∧
      ((b = -9/4 ∧ y = 4/15) ∨ (b = 9/4 ∧ y = -4/15))) := by
  constructor
  · intro data
    obtain ⟨hk,_,e₁⟩ := data 1 (by norm_num)
    have e₂ := (data 2 (by norm_num)).2.2
    have e₃ := (data 3 (by norm_num)).2.2
    unfold residual at e₁ e₂ e₃
    have quad : (y-4/15)*(y+4/15) = 0 := by
      linear_combination e₁/2 - e₂ + e₃/2
    have pole : b^2-3*(a-1) = 0 := by
      linear_combination 54*e₁ - 72*e₂ + 27*e₃
    have lin : 5*y^2-2*b*y/5+(a+1)/25-(a+4)/9 = 0 := by
      linear_combination (-5/2)*e₁ + 4*e₂ - (3/2)*e₃
    refine ⟨by nlinarith, ?_⟩
    rcases mul_eq_zero.mp quad with h|h
    · rw [show y = 4/15 by linarith] at lin
      have hb : (b+9/4)^2 = 0 := by
        linear_combination (-675/16)*lin + pole
      have hb' := sq_eq_zero_iff.mp hb
      exact ⟨by nlinarith [congrArg (fun x : ℝ => x^2) (show b = -9/4 by linarith)],
        Or.inl ⟨by linarith, by linarith⟩⟩
    · rw [show y = -4/15 by linarith] at lin
      have hb : (b-9/4)^2 = 0 := by
        linear_combination (-675/16)*lin + pole
      have hb' := sq_eq_zero_iff.mp hb
      exact ⟨by nlinarith [congrArg (fun x : ℝ => x^2) (show b = 9/4 by linarith)],
        Or.inr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨rfl,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ z _
    all_goals unfold residual
    all_goals exact ⟨by ring, by ring, by ring⟩

theorem regular (z : ℝ) (hz : 0 < z) :
    0 < (z+43/16)*(z+4)-(9/4)^2 := by
  nlinarith [sq_nonneg z]

end Portal
#print axioms Portal.classify
#print axioms Portal.regular
