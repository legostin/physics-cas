module

public import PhysicsCAS.Tone

/-! Necessary inequalities for fitting one common sinusoid to a whole time series.
    Match unknown signs of the two quadratures, then cover a frequency interval. -/
@[expose] public section
noncomputable section
namespace SweepLaw

/-- The error of either quadrature is bounded uniformly on one frequency cell. -/
theorem response {a b c s u v e : ℝ} (hu : |u-c| ≤ e) (hv : |v-s| ≤ e) :
    |(a*u+b*v)-(a*c+b*s)| ≤ e*(|a|+|b|) := by
  rw [show a*u+b*v-(a*c+b*s) = (u-c)*a+(v-s)*b by ring, mul_add]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hv (abs_nonneg _))

def Row (a b k offset drift t c s e y w : ℝ) : Prop :=
    y ≤ offset + t*drift + a*c + b*s + e*(|a|+|b|) + k*w

/-- One observation implies two signed linear inequalities. -/
theorem sides {a b k offset drift t c s e y w u v : ℝ}
    (hu : |u-c| ≤ e) (hv : |v-s| ≤ e)
    (obs : |offset+t*drift+a*u+b*v-y| ≤ k*w) :
    Row a b k offset drift t c s e y w ∧
    Row a b k (-offset) drift (-t) (-c) (-s) e (-y) w := by
  have h := abs_le.mp (response (a := a) (b := b) hu hv)
  have l := abs_le.mp obs
  unfold Row
  constructor <;> linarith

theorem combine {a b k d m n t u c s e h w C S E H W p q : ℝ}
    (i : Row a b k m d t c s e h w) (j : Row a b k n d u C S E H W)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Row a b k (p*m+q*n) d (p*t+q*u) (p*c+q*C) (p*s+q*S) (p*e+q*E) (p*h+q*H) (p*w+q*W) := by
  unfold Row at *
  linarith only [mul_le_mul_of_nonneg_left i hp, mul_le_mul_of_nonneg_left j hq]

def Cut (a b k c s e h w : ℝ) : Prop :=
    h ≤ a*c + b*s + e*(|a|+|b|) + k*w

theorem cancel {a b k d c s e h w : ℝ}
    (r : Row a b k 0 d 0 c s e h w) : Cut a b k c s e h w := by
  simpa [Row, Cut] using r

def Valid (x y bound c s e h w : ℝ) : Prop :=
   x*c+e ≤ 0 ∧ y*s+e ≤ 0 ∧ 0 < w ∧ bound*w ≤ h

theorem certified {a b k c s e h w x y bound : ℝ}
    (ha : |a| * x = a) (hb : |b| * y = b)
    (r : Cut a b k c s e h w) (ok : Valid x y bound c s e h w) :
    bound ≤ k := by
  obtain ⟨hc,hs,hw,hh⟩ := ok
  have f := mul_nonpos_of_nonneg_of_nonpos (abs_nonneg a) hc
  have g := mul_nonpos_of_nonneg_of_nonpos (abs_nonneg b) hs
  rw [mul_add, ← mul_assoc, ha] at f
  rw [mul_add, ← mul_assoc, hb] at g
  apply le_of_mul_le_mul_right _ hw
  unfold Cut at r
  linarith

theorem signs (a b : ℝ) :
    (|a| * (-1) = a ∧ |b| * (-1) = b) ∨
    (|a| * (-1) = a ∧ |b| * 1 = b) ∨
    (|a| * 1 = a ∧ |b| * (-1) = b) ∨
    (|a| * 1 = a ∧ |b| * 1 = b) := by
  rcases le_total a 0 with ha|ha <;> rcases le_total b 0 with hb|hb <;>
    simp [abs_of_nonpos, abs_of_nonneg, ha, hb]

/-- A fixed prediction fails on new data even for the most favourable correction. -/
theorem locked {y error k w z : ℝ} (hz : |z| ≤ error)
    (bad : k*w < |y|-error) : ¬|y+z| ≤ k*w := by
  intro h
  have := abs_sub_le (y+z) 0 z
  rw [add_sub_cancel_right, sub_zero, zero_sub, abs_neg] at this
  linarith

end SweepLaw
