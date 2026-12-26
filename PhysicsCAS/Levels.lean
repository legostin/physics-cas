module

public import PhysicsCAS.Orbit

/-! Co-located freely falling levels and ratios of transition frequencies.
    Conditional on the same positive reference acceleration and the local mass law. -/
@[expose] public section
noncomputable section
namespace LevelLaw

/-- Differentiate the transition energy in a common potential coordinate.
    The common part b is removed by comparing two such transitions. -/
theorem line (low high dl dh b : ℝ) (h : low < high) (hp : 0 < low) :
    (high * (b - dh/high) - low * (b - dl/low)) / (high-low) =
      b - (dh-dl)/(high-low) := by
  have hn := (hp.trans h).ne'
  have hp' := hp.ne'
  have hgap := (sub_pos.mpr h).ne'
  field_simp
  ring

/-- The small fractional energy gap suppresses state-dependent accelerations. -/
theorem suppression (a b x y : ℝ) (h : a < b) (hp : 0 < a) :
    y-x = ((b-a)/b) * ((b*y-a*x)/(b-a)-x) := by
  have hn := (hp.trans h).ne'
  have hgap := (sub_pos.mpr h).ne'
  field_simp
  ring

theorem universal (a b k : ℝ) (h : a < b) :
    (b*k-a*k)/(b-a) = k := by
  rw [div_eq_iff (sub_pos.mpr h).ne']
  ring

/-- Strict positivity makes clearing a reading's denominator reversible. -/
theorem band (lo hi a b : ℝ) (h : 0 < b) :
    (lo ≤ a/b ∧ a/b ≤ hi) ↔ (lo*b-a ≤ 0 ∧ a-hi*b ≤ 0) := by
  rw [le_div_iff₀ h, div_le_iff₀ h, sub_nonpos, sub_nonpos]

theorem chart (x n b : ℝ) (h : 0 < b) :
    (0 < x/b ↔ 0 < x) ∧ b*(1/b) = 1 ∧ n*(1/b) = n/b := by
  rw [mul_one_div, mul_one_div, div_self h.ne', div_pos_iff_of_pos_right h]
  simp

/-- Compose Eotvos readings exactly, with their respective mean denominators. -/
theorem compare (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    let e := fun (a b : ℝ) => 2*(a-b)/(a+b)
    (1-e u v * e u w/4)*e v w = e u w - e u v := by
  dsimp
  have huv := (add_pos hu hv).ne'
  have huw := (add_pos hu hw).ne'
  have hvw := (add_pos hv hw).ne'
  field_simp
  ring

/-- In a common section, interpolation realizes every intermediate reading. -/
theorem segment (a b x y t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ht : x/a ≤ t) (hu : t ≤ y/b) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 < (1-s)*a+s*b ∧
      ((1-s)*x+s*y)/((1-s)*a+s*b) = t := by
  obtain ⟨s, hs, he, hd, hr⟩ := OrbitLaw.ratioSegment a b x y t ha hb ht hu
  exact ⟨s, hs, he, hd, (div_eq_iff hd.ne').mpr hr⟩

end LevelLaw
