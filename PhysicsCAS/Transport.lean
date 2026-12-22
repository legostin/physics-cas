module

public import PhysicsCAS.Profile
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Shape information for an arbitrary differentiable trajectory. -/
@[expose] public section
noncomputable section
namespace Transport

open Set

/-- Clock s' = 1/w. The observed increment equals a weighted rate
    evaluated at an interior point times the elapsed clock time. -/
theorem mean {f v s w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (fc : ContinuousOn f (Icc a b)) (sc : ContinuousOn s (Icc a b))
    (df : ∀ x ∈ Ioo a b, HasDerivAt f (v x) x)
    (ds : ∀ x ∈ Ioo a b, HasDerivAt s (1 / w x) x)
    (hw : ∀ x ∈ Ioo a b, 0 < w x) :
    ∃ c ∈ Ioo a b, (s b - s a) * (w c * v c) = f b - f a := by
  obtain ⟨c,hc,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f v hab fc df
    s (fun x => 1 / w x) sc ds
  refine ⟨c,hc,?_⟩
  have hp := hw c hc
  change (s b - s a) * v c = (f b - f a) * (1 / w c) at he
  field_simp at he
  linarith

/-- Multiplication by a sign covers both strict increases and decreases. -/
theorem sign {p q : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hc : ContinuousOn p (Icc a b))
    (hp : ∀ x ∈ Ioo a b, HasDerivAt p (q x) x)
    (h : 0 < d * (p b - p a)) :
    ∃ x ∈ Ioo a b, 0 < d * q x := by
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope p q hab hc hp
  refine ⟨x,hx,?_⟩
  rw [e, ← mul_div_assoc]
  exact div_pos h (sub_pos.mpr hab)

/-- From an endpoint discrepancy to a strict rate change in the interval. -/
theorem right {p q : ℝ → ℝ} {a b c d m t : ℝ} (hc : c ∈ Ioo a b)
    (hp : ContinuousOn p (Icc a b))
    (hq : ∀ x ∈ Ioo a b, HasDerivAt p (q x) x)
    (ht : 0 < t) (he : t * p c = m) (h : 0 < d * (t * p b - m)) :
    ∃ x ∈ Ioo a b, 0 < d * q x := by
  have hs : 0 < d * (p b - p c) := by
    apply pos_of_mul_pos_right _ ht.le
    rw [← he] at h
    linarith
  obtain ⟨x,hx,hh⟩ := sign hc.2 (hp.mono (Icc_subset_Icc hc.1.le le_rfl))
    (fun x h => hq x ⟨hc.1.trans h.1,h.2⟩) hs
  exact ⟨x,⟨hc.1.trans hx.1,hx.2⟩,hh⟩

theorem left {p q : ℝ → ℝ} {a b c d m t : ℝ} (hc : c ∈ Ioo a b)
    (hp : ContinuousOn p (Icc a b))
    (hq : ∀ x ∈ Ioo a b, HasDerivAt p (q x) x)
    (ht : 0 < t) (he : t * p c = m) (h : 0 < d * (m - t * p a)) :
    ∃ x ∈ Ioo a b, 0 < d * q x := by
  have hs : 0 < d * (p c - p a) := by
    apply pos_of_mul_pos_right _ ht.le
    rw [← he] at h
    linarith
  obtain ⟨x,hx,hh⟩ := sign hc.1 (hp.mono (Icc_subset_Icc le_rfl hc.2.le))
    (fun x h => hq x ⟨h.1,h.2.trans hc.2⟩) hs
  exact ⟨x,⟨hx.1,hx.2.trans hc.2⟩,hh⟩

theorem clock {x : ℝ} (hx : 0 < 1+x) :
    HasDerivAt (fun t : ℝ => Real.log (1+t)) (1/(1+x)) x := by
  exact ((hasDerivAt_id' x).const_add 1).log hx.ne'

/-- For dimensionless radial distance V = c / (H r_d). -/
theorem deceleration {x v dv q : ℝ} (hv : 0 < v)
    (he : q = -(1+x)*dv/v-1) : v + (1+x)*dv = -q*v := by
  rw [he]
  field_simp
  ring

/-- Dual norm for the error ellipse with correlation rho. -/
theorem ellipse {x y r a b : ℝ} (hr : r^2 < 1)
    (h : x^2-2*r*x*y+y^2 ≤ 1-r^2) :
    (a*x+b*y)^2 ≤ a^2+2*r*a*b+b^2 := by
  have hn : 0 ≤ a^2+2*r*a*b+b^2 := by
    nlinarith [sq_nonneg (a+r*b),mul_nonneg (sub_nonneg.mpr hr.le) (sq_nonneg b)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hr)
  have hs := mul_le_mul_of_nonneg_left h hn
  nlinarith [sq_nonneg ((a*r+b)*x-(a+r*b)*y)]

/-- In a flat expanding geometry, two measurements can force an earlier
    accelerating epoch and a later decelerating epoch. The conclusion
    does not locate an exact zero of the deceleration parameter. -/
def Reversal (a b M L U : ℝ) : Prop :=
  ∀ F V q : ℝ → ℝ, F 0 = 0 →
    (∀ x ∈ Icc 0 b, 0 < V x) →
    (∀ x ∈ Icc 0 b, HasDerivAt F (V x) x) →
    (∀ x ∈ Icc 0 b, HasDerivAt (fun t => (1+t)*V t) (-q x * V x) x) →
    F a ≤ M → L ≤ V a → V b ≤ U →
    (∃ x ∈ Ioo 0 a, q x < 0) ∧ (∃ y ∈ Ioo a b, 0 < q y)

theorem reversal {a b M L U s : ℝ} (ha : 0 < a) (hb : a < b) (hl : 0 < L)
    (hs : 0 < s) (hs' : s ≤ Real.log (1+a))
    (h₁ : M < s*((1+a)*L)) (h₂ : (1+b)*U < (1+a)*L) :
    Reversal a b M L U := by
  intro F V q h₀ hv hf hp hm hL hU
  let P := fun x => (1+x)*V x
  let Q := fun x => -q x*V x
  let S := fun x : ℝ => Real.log (1+x)
  have pc : ContinuousOn P (Icc 0 b) := fun x hx => (hp x hx).continuousAt.continuousWithinAt
  have sub : Icc 0 a ⊆ Icc 0 b := Icc_subset_Icc le_rfl hb.le
  have fc : ContinuousOn F (Icc 0 a) := fun x hx =>
    (hf x (sub hx)).continuousAt.continuousWithinAt
  have sc : ContinuousOn S (Icc 0 a) := fun x hx =>
    (clock (show 0 < 1+x by linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨c,hc,he⟩ := mean (w:=fun x => 1+x) (v:=V) ha fc sc
    (fun x hx => hf x (sub (Ioo_subset_Icc_self hx)))
    (fun x hx => clock (by linarith [hx.1])) (fun x hx => by linarith [hx.1])
  have hs0 : S 0 = 0 := by simp [S]
  rw [hs0, h₀, sub_zero, sub_zero] at he
  have hv₁ : (1+a)*L ≤ P a := mul_le_mul_of_nonneg_left hL (by linarith)
  have hpos : 0 < S a := hs.trans_le hs'
  have hsa : F a < S a * P a :=
    hm.trans_lt (h₁.trans_le (mul_le_mul hs' hv₁ (by positivity) hpos.le))
  have hpb : P b < P a :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hU (by linarith)) (h₂.trans_le hv₁)
  constructor
  · obtain ⟨x,hx,h⟩ := right (d:=1) (q:=Q) (p:=P) hc (pc.mono sub)
      (fun x h => hp x (sub (Ioo_subset_Icc_self h))) hpos he (by linarith)
    refine ⟨x,hx,?_⟩
    simp only [Q,one_mul] at h
    exact neg_pos.mp (pos_of_mul_pos_left h (hv x (sub (Ioo_subset_Icc_self hx))).le)
  · have sub' : Icc a b ⊆ Icc 0 b := Icc_subset_Icc ha.le le_rfl
    obtain ⟨x,hx,h⟩ := sign (d:=-1) (q:=Q) hb (pc.mono sub')
      (fun x h => hp x (sub' (Ioo_subset_Icc_self h))) (by linarith)
    refine ⟨x,hx,?_⟩
    simp only [Q,neg_mul,one_mul,neg_neg] at h
    exact pos_of_mul_pos_left h (hv x (sub' (Ioo_subset_Icc_self hx))).le

end Transport
