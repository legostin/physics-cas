module

public import PhysicsCAS

@[expose] public section
namespace PhysicsCAS.Measure

/-- Rational boxes with a common positive integer scale on each axis. -/
structure Box where
  left : ℤ
  right : ℤ
  low : ℤ
  high : ℤ

def Fits (sx sy : ℕ) (boxes : List Box) (x y : ℝ) : Prop :=
  ∃ r ∈ boxes, r.left ≤ sx * x ∧ sx * x ≤ r.right ∧
    r.low ≤ sy * y ∧ sy * y ≤ r.high

def check (boxes : List Box) (d : ℤ) : Bool :=
  boxes.all fun a => boxes.all fun b =>
    decide (a.right - b.left ≤ d ∨ a.high < b.low ∨ b.high < a.low)

theorem diameter {sx sy : ℕ} {boxes : List Box} {d : ℤ} (hs : 0 < sx)
    (h : check boxes d = true) (x z y : ℝ)
    (hx : Fits sx sy boxes x y) (hz : Fits sx sy boxes z y) :
    x - z ≤ (d : ℝ) / sx := by
  obtain ⟨a, ha, _, ax, ay, ya⟩ := hx
  obtain ⟨b, hb, bz, _, by', yb⟩ := hz
  unfold check at h
  have both := List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb
  rw [decide_eq_true_eq] at both
  rcases both with small | apart | apart
  · have c : (a.right : ℝ) - b.left ≤ d := by exact_mod_cast small
    apply (le_div_iff₀ (show 0 < (sx : ℝ) by exact_mod_cast hs)).mpr
    linarith
  · have c : (a.high : ℝ) < b.low := by exact_mod_cast apart
    linarith
  · have c : (b.high : ℝ) < a.low := by exact_mod_cast apart
    linarith

end PhysicsCAS.Measure
