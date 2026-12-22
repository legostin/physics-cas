module

public import PhysicsCAS.Waves

/-! Scalar transfers, pole guards, and detuning of two wave reductions. -/
@[expose] public section
noncomputable section

namespace Response

theorem window {d n l h : ℝ} (hd : d ≠ 0) (lo : l ≤ n/d) (hi : n/d ≤ h) :
    (d ≤ 0 ∧ h*d ≤ n ∧ n ≤ l*d) ∨ (0 ≤ d ∧ n ≤ h*d ∧ l*d ≤ n) := by
  rcases lt_or_gt_of_ne hd with a|a
  · exact Or.inl ⟨a.le, (div_le_iff_of_neg a).mp hi, (le_div_iff_of_neg a).mp lo⟩
  · exact Or.inr ⟨a.le, (div_le_iff₀ a).mp hi, (le_div_iff₀ a).mp lo⟩

theorem equal {a b c d : ℝ} (h : b ≠ 0) (k : d ≠ 0) :
    a/b = c/d ↔ a*d-c*b=0 := by
  rw [div_eq_div_iff h k, sub_eq_zero]

theorem product {l h s t x y : ℝ} (a : l ≤ x) (b : x ≤ h) (c : s ≤ y) (d : y ≤ t) :
    l*y+s*x-l*s ≤ x*y ∧ h*y+t*x-h*t ≤ x*y ∧
    x*y ≤ h*y+s*x-h*s ∧ x*y ≤ l*y+t*x-l*t := by
  have p := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr c)
  have r := mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr d)
  have v := mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c)
  have u := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr d)
  constructor
  · linear_combination p
  refine ⟨?_,?_,?_⟩
  · linear_combination r
  · linear_combination v
  · linear_combination u

/-- Cross-multiplied responses with spatial (p) and temporal (c) coupling. -/
def mismatch (p c m q z : ℝ) : ℝ :=
  (q+p/2-z)*((q-z)*(q+m-z)-c*z) - (q+m-z)*((q-z)*(q+p/2-z)-p*q)

theorem cone {p c m q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    mismatch p c m q q = 0 ↔ m=c/2 := by
  rw [show mismatch p c m q q = p*q*(m-c/2) by unfold mismatch; ring]
  exact ⟨fun h => sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero hp hq)),
         fun h => by rw [h]; ring⟩

theorem detune (p c q t : ℝ) :
    mismatch p c (c/2) q (q+t) = t*((c-p)*q-c*p/2)+c*t^2 := by
  unfold mismatch
  ring

/-- At nonzero couplings the linear term cannot vanish at two different q. -/
theorem slope {p c a b : ℝ} (hp : p ≠ 0) (hc : c ≠ 0) (hne : a ≠ b)
    (ha : (c-p)*a-c*p/2=0) (hb : (c-p)*b-c*p/2=0) : False := by
  have h : c-p=0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination ha-hb
  rw [h] at ha
  apply mul_ne_zero hc hp
  linear_combination -2*ha

end Response
