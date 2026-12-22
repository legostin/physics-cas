module

public import PhysicsCAS.Drive

/-! Bounds used after eliminating the unknown pulse. -/
@[expose] public section
noncomputable section

namespace Enclose

/-- A single shared perturbation acts on both a coefficient and an offset. -/
theorem shared {m v a b e d : ℝ} (he : |e| ≤ 1) (hd : |v-m| ≤ d) :
    |e*(a*v+b)| ≤ |a*m+b| + |a| * d := by
  rw [abs_mul]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) he)
  rw [show a*v+b=a*m+b+a*(v-m) by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hd (abs_nonneg a)) _

/-- The refinement uses a single unknown lag shared by all entries. -/
theorem refine {x r t a h w : ℝ}
    (ht : t=r*x) (hr : |r-a| ≤ h) (hx : |x| ≤ w) :
    |t-a*x| ≤ h*w := by
  rw [ht, ← sub_mul, abs_mul]
  exact mul_le_mul hr hx (abs_nonneg _) (le_trans (abs_nonneg _) hr)

/-- A real single hidden coordinate has a positive rank-at-most-one residue. -/
theorem residue (x y : ℝ) : 0 ≤ x^2 ∧ 0 ≤ y^2 ∧ x^2*y^2=(x*y)^2 := by
  exact ⟨sq_nonneg _,sq_nonneg _,by ring⟩

/-- Error in the scalar contrast when the source monitor is miscalibrated. -/
theorem gain {d g u v s q w t z : ℝ}
    (hs : |v| ≤ s*u) (hg : |1-w*g| ≤ d)
    (hz : z=q*u+v-t*u-w*(g*v)) :
    |z-(q-t)*u| ≤ d*s*u := by
  rw [hz, show q*u+v-t*u-w*(g*v)-(q-t)*u=(1-w*g)*v by ring, abs_mul, mul_assoc]
  exact mul_le_mul hg hs (abs_nonneg _) (le_trans (abs_nonneg _) hg)

/-- A positive signed margin separates every member of an outer family. -/
theorem separate {m l q u a z z' e : ℝ}
    (hm : 0 < m) (ha : 0 ≤ a) (hu : a ≤ u)
    (hq : m+l ≤ q) (hz : |z-q*u| ≤ l*u)
    (herr : |z'-z| ≤ e) (he : e < m*a) : 0 < z' := by
  have bound := mul_le_mul_of_nonneg_right hq (ha.trans hu)
  have low := mul_le_mul_of_nonneg_left hu hm.le
  linarith only [bound,low,(abs_le.mp hz).1,(abs_le.mp herr).1,he]

/-- Two radial bounds constrain the whole affine extension to the left. -/
theorem line {a b c d x l r : ℝ} (hr : l < r) (hx : x ≤ l)
    (hl : c + d*l ≤ a + b*l) (hu : a+b*r ≤ c+d*r) :
    c+d*x ≤ a+b*x := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hr)
  have h1 := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (hx.trans hr.le))
  have h2 := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hx)
  linear_combination h1 + h2

end Enclose
