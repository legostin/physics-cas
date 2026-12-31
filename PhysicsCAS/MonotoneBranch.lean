module

public import PhysicsCAS.PowerTest
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A one-sided comparison principle. No sign or derivative condition is
required at negative values. Separate branches need not be comparable. -/
@[expose] public section
noncomputable section
namespace MonotoneBranch
open Set Filter Topology
set_option maxHeartbeats 1000000

theorem leftMax {a b t s : ℝ} {f : ℝ → ℝ} (at' : a < t) (tb : t ≤ b)
    (d : HasDerivAt f s t) (hm : IsMaxOn f (Icc a b) t) : 0 ≤ s := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp d).1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds at')] with x xt ax
  rw [slope_def_field]
  have h : x < t := xt
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm (show x ∈ Icc a b from
    ⟨le_of_lt ax,h.le.trans tb⟩))) (sub_nonpos.mpr h.le)

theorem compare {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioc a b, 0 ≤ f x → ∃ d < (0:ℝ), HasDerivAt f d x)
    (hb : 0 ≤ f b) : f b < f a := by
  by_contra! h
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc
  have mx : f b ≤ f t := hm (right_mem_Icc.mpr hab.le)
  rcases ht.1.eq_or_lt with e|lt
  · subst t
    obtain ⟨s,hs,d⟩ := hd b ⟨hab,le_rfl⟩ hb
    exact hs.not_ge (leftMax hab le_rfl d (fun _ hx => (hm hx).trans h))
  · obtain ⟨s,hs,d⟩ := hd t ⟨lt,ht.2⟩ (hb.trans mx)
    exact hs.not_ge (leftMax lt ht.2 d hm)

theorem scaleSlope {E : ℝ → ℝ} {t d : ℝ} {n : ℕ} (ht : 0 < t)
    (h : HasDerivAt E d t) (hs : t*d < (n:ℝ)*E t) :
    ∃ r < (0:ℝ), HasDerivAt (fun u => E u / u^n) r t := by
  have hp : 0 < t^n := by positivity
  refine ⟨_,?_,h.fun_div ((hasDerivAt_id' t).fun_pow n) hp.ne'⟩
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hp)
  have h₁ := mul_lt_mul_of_pos_right hs hp
  apply neg_of_mul_neg_right _ ht.le
  cases n with
  | zero => simpa using h₁
  | succ k =>
    simp only [Nat.succ_sub_one, pow_succ] at h₁ ⊢
    linarith

theorem scaled {a b : ℝ} {E : ℝ → ℝ} {n : ℕ}
    (ha : 0 < a) (hab : a < b) (hc : ContinuousOn E (Icc a b))
    (hd : ∀ t ∈ Ioc a b, 0 ≤ E t → ∃ d, HasDerivAt E d t ∧ t*d < (n:ℝ)*E t)
    (hb : 0 ≤ E b) : E b / b^n < E a / a^n := by
  have pos : 0 < b := ha.trans hab
  refine compare (f:=fun u => E u/u^n) hab (hc.div (by fun_prop)
    (fun x hx => (pow_pos (ha.trans_le hx.1) n).ne')) ?_ (div_nonneg hb (by positivity))
  intro x hx he
  have px := ha.trans hx.1
  obtain ⟨d,hd,hs⟩ := hd x hx ((le_div_iff₀ (pow_pos px n)).mp he |>.trans'
    (by rw [zero_mul]))
  exact scaleSlope px hd hs

end MonotoneBranch
