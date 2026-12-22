module

public import PhysicsCAS.Relations

/-! Inversion of a family of positive implicit response laws. -/
@[expose] public section
noncomputable section
namespace Scaling
open Set

def rate (k n : ℕ) (y b w : ℝ) := y^k * (1 - (b/y)^n) / w

/-- For fixed predictor and positive multiplier the inverse is strictly
    increasing on the physical branch. The case b = 0 covers a pure power. -/
theorem rising {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {b w y z : ℝ}
    (hb : 0 ≤ b) (hw : 0 < w) (hy : 0 < y) (h : b ≤ y) (lt : y < z) :
    rate k n y b w < rate k n z b w := by
  have hz := hy.trans lt
  have p : 0 < 1 - (b/z)^n :=
    sub_pos.mpr (pow_lt_one₀ (div_nonneg hb hz.le) ((div_lt_one hz).mpr (h.trans_lt lt)) hn.ne')
  have q : 1 - (b/y)^n ≤ 1 - (b/z)^n :=
    sub_le_sub_left (pow_le_pow_left₀ (div_nonneg hb hz.le)
      (div_le_div_of_nonneg_left hb hy lt.le) n) 1
  exact div_lt_div_of_pos_right
    ((mul_le_mul_of_nonneg_left q (pow_nonneg hy.le k)).trans_lt
      (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ lt hy.le hk.ne') p)) hw

/-- Going to a smaller baseline and a smaller positive denominator
    at the same response cannot lower the inferred coefficient. -/
theorem corner {k n : ℕ} {b d w v y : ℝ}
    (hd : 0 ≤ d) (hb : d ≤ b) (hw : 0 < w) (hv : w ≤ v)
    (hy : 0 < y) (h : b ≤ y) :
    rate k n y b v ≤ rate k n y d w := by
  have q : 1 - (b/y)^n ≤ 1 - (d/y)^n := sub_le_sub_left
    (pow_le_pow_left₀ (div_nonneg hd hy.le) (div_le_div_of_nonneg_right hb hy.le) _) 1
  have p : 0 ≤ 1 - (b/y)^n := sub_nonneg.mpr
    (pow_le_one₀ (div_nonneg (hd.trans hb) hy.le) ((div_le_one hy).mpr h))
  unfold rate
  exact (div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hy.le k) p) hw hv).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left q (pow_nonneg hy.le k)) hw.le)

/-- Intermediate values are attained along the segment joining the
    opposite input corners, even if its first endpoint is off the branch. -/
theorem realize {k n : ℕ} {y b w : ℝ → ℝ}
    (cy : ContinuousOn y (Icc 0 1)) (cb : ContinuousOn b (Icc 0 1))
    (cw : ContinuousOn w (Icc 0 1))
    (hy : ∀ t ∈ Icc (0:ℝ) 1, 0 < y t) (hw : ∀ t ∈ Icc (0:ℝ) 1, 0 < w t)
    {c : ℝ} (lo : rate k n (y 0) (b 0) (w 0) ≤ c)
    (hi : c ≤ rate k n (y 1) (b 1) (w 1)) :
    ∃ t ∈ Icc (0:ℝ) 1, rate k n (y t) (b t) (w t) = c := by
  have cont : ContinuousOn (fun t => rate k n (y t) (b t) (w t)) (Icc 0 1) :=
    ((cy.pow k).mul (continuousOn_const.sub
      ((cb.div cy (fun t h => (hy t h).ne')).pow n))).div cw (fun t h => (hw t h).ne')
  exact intermediate_value_Icc zero_le_one cont ⟨lo,hi⟩

theorem clash {lo hi : ℝ} (bad : hi < lo) :
    ¬ ∃ c : ℝ, lo ≤ c ∧ c ≤ hi := by
  rintro ⟨c,l,h⟩
  exact (not_le.mpr bad) (l.trans h)

theorem common {ι : Type} (l h : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (lower : ∀ i, l i ≤ c) (upper : ∀ i, c ≤ h i) :
    ∃ u : ℝ, 0 ≤ u ∧ ∀ i, u ∈ Icc (l i) (h i) :=
  ⟨c,hc,fun i => ⟨lower i,upper i⟩⟩

end Scaling
