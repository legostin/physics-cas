import PhysicsCAS

namespace Currents

/-- A neutral Higgs and universal charges fix the two neutral-atom coefficients. -/
theorem neutral (q u d l e : ℝ) (hu : u-q = 0) (hd : d-q = 0)
    (he : e-l = 0) (hw : 9*q + 3*l = 0) :
    2*u+d+e = 0 ∧ u+2*d = -l := by
  constructor <;> linarith

/-- With fewer than three right-handed singlets, pad missing charges by zero. -/
theorem two (l a b : ℝ) (g : 3*l-a-b = 0) (c : 3*l^3-a^3-b^3 = 0) :
    l = 0 ∧ a + b = 0 := by
  have prod : l * (5*l^2 + 3*(a-b)^2) = 0 := by
    rw [show b = 3*l-a by linarith] at c ⊢
    linear_combination (-4/3) * c
  have hl : l = 0 := by
    rcases mul_eq_zero.mp prod with h | h
    · exact h
    · nlinarith [sq_nonneg (a-b)]
  exact ⟨hl, by linarith⟩

/-- Necessary and sufficient after reducing the visible spectrum.
    Two singlets share charge a. The third has charge b. -/
theorem paired (l a b : ℝ) :
    (3*l-2*a-b = 0 ∧ 3*l^3-2*a^3-b^3 = 0) ↔
    ((a = l ∧ b = l) ∨ (a = 4*l ∧ b = -5*l)) := by
  constructor
  · rintro ⟨g,c⟩
    have prod : (a-l)^2 * (a-4*l) = 0 := by
      rw [show b = 3*l-2*a by linarith] at c
      linear_combination (1/6) * c
    rcases mul_eq_zero.mp prod with h | h
    · have := sq_eq_zero_iff.mp h
      left
      constructor <;> linarith
    · right
      constructor <;> linarith
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> constructor <;> ring

/-- Three independent charges with the linear anomaly already eliminated.
    The exceptional line cannot be recovered by ordinary division. -/
theorem family (l x y : ℝ) :
    3*l^3-(l+x)^3-(l+y)^3-(l-x-y)^3 = 0 ↔
    ((x = 0 ∧ y = 0) ∨
      (x^2+x*y+y^2 ≠ 0 ∧ l = x*y*(x+y)/(2*(x^2+x*y+y^2)))) := by
  by_cases h : x^2+x*y+y^2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg (x+y), sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg (x+y), sq_nonneg x]
    simp [hx,hy]
    ring
  · rw [eq_div_iff (mul_ne_zero (by norm_num) h)]
    constructor
    · intro c
      right
      exact ⟨h, by linear_combination (-1/3) * c⟩
    · rintro (⟨rfl,rfl⟩ | ⟨_,c⟩)
      · ring
      · linear_combination (-3) * c

/-- Exact rescaling of a signed row at a positive total strength. -/
theorem threshold (a b c t s v : ℝ) (ht : 0 < t) (total : s + v = t) :
    (a*s+b*v ≤ c) ↔ ((a-c/t)*s+(b-c/t)*v ≤ 0) := by
  have h : c/t*s+c/t*v = c := by
    rw [← mul_add, total, div_mul_cancel₀ _ ht.ne']
  constructor <;> intro <;> linarith

/-- Pairing an upper and a lower row on the sector ratio. -/
theorem eliminate (a b c d r : ℝ) (pos : 0 < b) (neg : d < 0)
    (hi : a + b*r ≤ 0) (lo : c + d*r ≤ 0) : b*c-d*a ≤ 0 := by
  have hd : 0 < -d := by linarith
  linear_combination (-d) * hi + b * lo

/-- Independent neutron and electromagnetic coefficients. -/
theorem matching (k s v : ℝ) (total : 0 < s + v)
    (nn : s - v = 0) (nc : s*k = 0) : k = 0 := by
  exact (mul_eq_zero.mp nc).resolve_left (by linarith)

end Currents
#print axioms Currents.neutral
#print axioms Currents.two
#print axioms Currents.paired
#print axioms Currents.family
#print axioms Currents.threshold
#print axioms Currents.eliminate
#print axioms Currents.matching
