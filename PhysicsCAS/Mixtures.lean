module
public import PhysicsCAS.Layered

/-! Bounds for positive mixtures on a whole interval of decay rates.
    All amplitudes refer to the first observation. -/
@[expose] public section
noncomputable section
namespace Mixtures
open Real Layered Finset Set

/-- Weighted later readings subtracted from one common early reading. -/
def response (b c d B C m : ℝ) :=
  B * (exp (-b*m) - exp (-c*m)) + C * (exp (-b*m) - exp (-d*m))

private def g (b c d B C m : ℝ) :=
  B+C - exp (b*m) - B*exp ((b-c)*m) + (1-C)*exp ((b-d)*m)

private def h (b c d B C m : ℝ) :=
  B*(c-b)*exp ((d-c)*m) - b*exp (d*m) + (1-C)*(b-d)

private def k (b c d B m : ℝ) :=
  B*(c-b)*(d-c)*exp (-c*m) - b*d

private theorem factor (b c d B C m : ℝ) :
    g b c d B C m = exp (b*m) * (response b c d B C m - dropAt d m) := by
  unfold g response dropAt
  rw [show (b-c)*m = b*m + -c*m by ring, show (b-d)*m = b*m + -d*m by ring,
      exp_add, exp_add]
  rw [show -b*m = -(b*m) by ring, exp_neg]
  field_simp
  ring

private theorem dg (b c d B C m : ℝ) :
    HasDerivAt (g b c d B C) (exp ((b-d)*m)*h b c d B C m) m := by
  convert (((((hasDerivAt_id' m).const_mul b).exp).const_sub (B+C)).sub
    ((((hasDerivAt_id' m).const_mul (b-c)).exp).const_mul B)).add
    ((((hasDerivAt_id' m).const_mul (b-d)).exp).const_mul (1-C)) using 1
  · rfl
  unfold h
  rw [show (b-c)*m = (b-d)*m + (d-c)*m by ring, show b*m = (b-d)*m + d*m by ring,
      exp_add, exp_add]
  ring

private theorem dh (b c d B C m : ℝ) :
    HasDerivAt (h b c d B C) (exp (d*m)*k b c d B m) m := by
  convert (((((hasDerivAt_id' m).const_mul (d-c)).exp).const_mul (B*(c-b))).sub
    ((((hasDerivAt_id' m).const_mul d).exp).const_mul b)).add_const ((1-C)*(b-d)) using 1
  · rfl
  unfold k
  rw [show (d-c)*m = d*m + -c*m by ring, exp_add]
  ring

private theorem up {f v p : ℝ → ℝ} {x y : ℝ}
    (der : ∀ r, HasDerivAt f (exp (p r)*v r) r) (lt : x < y) (inc : f x ≤ f y) :
    ∃ t ∈ Ioo x y, 0 ≤ v t := by
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f _ lt
    (fun r _ => (der r).continuousAt.continuousWithinAt) (fun r _ => der r)
  refine ⟨t,ht,?_⟩
  by_contra! hn
  have neg := mul_neg_of_pos_of_neg (exp_pos (p t)) hn
  rw [e] at neg
  exact neg.not_ge (div_nonneg (sub_nonneg.mpr inc) (sub_pos.mpr lt).le)

private theorem down {f v p : ℝ → ℝ} {x y : ℝ}
    (der : ∀ r, HasDerivAt f (exp (p r)*v r) r) (lt : x < y) (dec : f y < f x) :
    ∃ t ∈ Ioo x y, v t < 0 := by
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f _ lt
    (fun r _ => (der r).continuousAt.continuousWithinAt) (fun r _ => der r)
  refine ⟨t,ht,?_⟩
  by_contra! hn
  exact (div_neg_of_neg_of_pos (sub_neg.mpr dec) (sub_pos.mpr lt)).not_ge
    (e ▸ mul_nonneg (exp_pos _).le hn)

variable {b c d B C l u m : ℝ}

/-- Two endpoint tests suffice even for an arbitrarily dense spectrum.
    If the rescaled difference changes from positive to negative to positive,
    its first derivative has signs ≥0,<0,>0, impossible by the second rescaling. -/
theorem endpoints (hb : 0 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hB : 0 ≤ B)
    (hl : 0 < l) (lo : dropAt d l ≤ response b c d B C l)
    (hi : dropAt d u ≤ response b c d B C u)
    (hm : l ≤ m) (hm' : m ≤ u) : dropAt d m ≤ response b c d B C m := by
  have pos₁ : 0 ≤ g b c d B C l := by
    rw [factor]
    exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr lo)
  have pos₂ : 0 ≤ g b c d B C u := by
    rw [factor]
    exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr hi)
  have start : g b c d B C 0 = 0 := by simp [g]; ring
  by_contra! neg
  have middle : g b c d B C m < 0 := by
    rw [factor]
    exact mul_neg_of_pos_of_neg (exp_pos _) (sub_neg.mpr neg)
  obtain ⟨x,hx,px⟩ := up (p:=fun r => (b-d)*r) (dg b c d B C) hl (start.le.trans pos₁)
  obtain ⟨y,hy,ny⟩ := down (p:=fun r => (b-d)*r) (dg b c d B C)
    (hm.lt_of_ne (by rintro rfl; exact pos₁.not_gt middle)) (middle.trans_le pos₁)
  obtain ⟨z,hz,pz⟩ := up (p:=fun r => (b-d)*r) (dg b c d B C)
    (hm'.lt_of_ne (by rintro rfl; exact pos₂.not_gt middle)) (middle.le.trans pos₂)
  obtain ⟨r,hr,nr⟩ := down (p:=fun r => d*r) (dh b c d B C)
    (hx.2.trans hy.1) (ny.trans_le px)
  obtain ⟨s,hs,ps⟩ := up (p:=fun r => d*r) (dh b c d B C)
    (hy.2.trans hz.1) (ny.le.trans pz)
  have anti : k b c d B s ≤ k b c d B r := by
    unfold k
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (hr.2.trans hs.1).le (neg_nonpos.mpr (hb.trans hbc))))
      (mul_nonneg (mul_nonneg hB (sub_nonneg.mpr hbc)) (sub_nonneg.mpr hcd))) _
  exact nr.not_ge (ps.trans anti)


/-- Three applicable measurements suffice when their weighted differences
    dominate the target at the two extreme rates. -/
theorem total {I : Type*} (s : Finset I) (m w : I → ℝ) (v o M : ℝ)
    (hb : 0 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hl : 0 < l) (lo : dropAt d l ≤ response b c d B C l)
    (hi : dropAt d u ≤ response b c d B C u)
    (hm : ∀ i ∈ s, l ≤ m i ∧ m i ≤ u) (hw : ∀ i ∈ s, 0 ≤ w i)
    {x y z : ℝ} (hx : readAt s m w v o M b ≤ x)
    (hy : y ≤ readAt s m w v o M c) (hz : z ≤ readAt s m w v o M d) :
    ∑ i ∈ s, w i * dropAt d (m i) ≤ B*(x-y)+C*(x-z) + v * response b c d B C M := by
  have id : (∑ i ∈ s, w i * response b c d B C (m i)) =
      B*(readAt s m w v o M b - readAt s m w v o M c) +
      C*(readAt s m w v o M b - readAt s m w v o M d) + v * response b c d B C M := by
    unfold response readAt
    simp only [neg_mul,mul_comm (m _) b,mul_comm (m _) c,mul_comm (m _) d,
      mul_comm M b,mul_comm M c,mul_comm M d,mul_add,mul_left_comm (w _) B,
      mul_left_comm (w _) C,mul_sub,sum_sub_distrib,sum_add_distrib,← mul_sum]
    ring
  refine le_trans (b:=∑ i ∈ s, w i * response b c d B C (m i)) ?_ ?_
  · exact sum_le_sum fun i h => mul_le_mul_of_nonneg_left
      (endpoints hb hbc hcd hB hl lo hi (hm i h).1 (hm i h).2) (hw i h)
  rw [id]
  exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub hx hy) hB)
    (mul_le_mul_of_nonneg_left (sub_le_sub hx hz) hC)) _

theorem threshold {I : Type*} (s : Finset I) (m w : I → ℝ) (v o M : ℝ)
    (hb : 0 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hl : 0 < l) (lo : dropAt d l < response b c d B C l)
    (hi : dropAt d u < response b c d B C u)
    (hm : ∀ i ∈ s, l ≤ m i ∧ m i ≤ u) (hw : ∀ i ∈ s, 0 ≤ w i)
    {x y z : ℝ} (hx : readAt s m w v o M b ≤ x)
    (hy : y ≤ readAt s m w v o M c) (hz : z ≤ readAt s m w v o M d)
    {a r t U : ℝ} (h : Box (response b c d B C M) a U)
    (hv : 0 ≤ v) (hu : 0 < U)
    (ht : B*(x-y)+C*(x-z)+r*U < t) (level : t ≤ ∑ i ∈ s, w i * dropAt d (m i)) :
    r < v := by
  by_contra! le
  have h₁ := total s m w v o M hb hbc hcd hB hC hl lo.le hi.le hm hw hx hy hz
  have h₂ := (mul_le_mul_of_nonneg_left h.2 hv).trans (mul_le_mul_of_nonneg_right le hu.le)
  exact ht.not_ge (level.trans (h₁.trans (add_le_add_right h₂ _)))

/-- General dual certificate. The pointwise hypothesis bounds each possible
    column, including rates not used by the finite search. The disturbance
    hypothesis accounts for joint calibration and measurement errors. -/
theorem dual {I J : Type*} (s : Finset I) (obs : Finset J) (m w : I → ℝ)
    (t a y e : J → ℝ) (v o M : ℝ) (reward : ℝ → ℝ) (penalty noise : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (price : ∀ i ∈ s, reward (m i) ≤ ∑ j ∈ obs, a j * exp (-m i*t j))
    (line : v * (∑ j ∈ obs, a j * exp (-M*t j)) ≤ penalty)
    (bias : ∑ j ∈ obs, a j = 0)
    (error : ∑ j ∈ obs, a j * e j ≤ noise)
    (model : ∀ j ∈ obs, readAt s m w v o M (t j) = y j + e j) :
    ∑ i ∈ s, w i * reward (m i) ≤ (∑ j ∈ obs, a j * y j) + noise + penalty := by
  have id : (∑ j ∈ obs, a j * readAt s m w v o M (t j)) =
      (∑ j ∈ obs, a j * y j) + ∑ j ∈ obs, a j * e j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j hj => by rw [model j hj, mul_add]
  unfold readAt at id
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,bias,zero_mul,
    add_zero,mul_left_comm (a _) v,← mul_sum] at id
  refine le_trans (b:=∑ i ∈ s, w i * (∑ j ∈ obs, a j * exp (-m i*t j))) ?_ ?_
  · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (price i hi) (hw i hi)
  have eq : (∑ i ∈ s, w i * (∑ j ∈ obs, a j * exp (-m i*t j))) =
      ∑ j ∈ obs, a j * ∑ i ∈ s, w i * exp (-m i*t j) := by
    simp only [mul_sum,mul_left_comm (w _) (a _)]
    rw [sum_comm]
  rw [eq]
  linear_combination id + error + line

end Mixtures

namespace Mixtures
open Real Layered Finset

theorem extremes {I : Type*} (s : Finset I) (m w : I → ℝ) (v o M d : ℝ)
    {x y : ℝ} (hx : readAt s m w v o M 0 ≤ x) (hy : y ≤ readAt s m w v o M d)
    {a r t U : ℝ} (h : Box (dropAt d M) a U)
    (hv : 0 ≤ v) (hu : 0 < U) (ht : x-y+r*U < t)
    (level : t ≤ ∑ i ∈ s, w i * dropAt d (m i)) : r < v := by
  have id : readAt s m w v o M 0 - readAt s m w v o M d + v * dropAt d M =
      ∑ i ∈ s, w i * dropAt d (m i) := by
    simp only [readAt,dropAt,mul_zero,exp_zero,mul_one,mul_sub,sum_sub_distrib,
      neg_mul,mul_comm d]
    ring
  by_contra! le
  have h₂ := (mul_le_mul_of_nonneg_left h.2 hv).trans (mul_le_mul_of_nonneg_right le hu.le)
  rw [← id] at level
  exact ht.not_ge (level.trans (add_le_add (sub_le_sub hx hy) h₂))

end Mixtures
