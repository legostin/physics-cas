module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! Two changes in a potential barrier. The fixed-path theorem does not assume
a particular potential. The other lemmas are local identities for a relaxed
branch. Numerical claims about a compactification are separate. -/
@[expose] public section
noncomputable section
namespace Barrier
open Set
set_option maxHeartbeats 1300000

def blend (w u v : ℝ) := (1-w)*u+w*v

theorem positive {w u v : ℝ} (lo : 0 < w) (hi : w < 1) (a : 0 < u) (b : 0 < v) :
    0 < blend w u v :=
  add_pos (mul_pos (sub_pos.mpr hi) a) (mul_pos lo b)

theorem equality {w u v p : ℝ} (lo : 0 < w) (hi : w < 1) (a : p ≤ u) (b : p ≤ v) :
    p = blend w u v ↔ p = u ∧ p = v := by
  unfold blend
  constructor
  · intro h
    have hu := mul_nonneg (sub_pos.mpr hi).le (sub_nonneg.mpr a)
    have hv := mul_nonneg lo.le (sub_nonneg.mpr b)
    constructor
    · apply a.eq_of_not_lt
      intro g
      linarith [mul_pos (sub_pos.mpr hi) (sub_pos.mpr g)]
    · apply b.eq_of_not_lt
      intro g
      linarith [mul_pos lo (sub_pos.mpr g)]
  · rintro ⟨rfl,rfl⟩
    ring

theorem control {w u v p : ℝ} (lo : 0 < w) (hi : w < 1) (a : p ≤ u) (b : p ≤ v) :
    p ≤ blend w u v := by
  unfold blend
  linarith [mul_nonneg (sub_pos.mpr hi).le (sub_nonneg.mpr a),
    mul_nonneg lo.le (sub_nonneg.mpr b)]

/-- On a compact fixed path P is the reference slope. U and W are the
positive slope losses at the two individual thresholds. A strict uniform
improvement is possible exactly when there is no common point of contact. -/
theorem profile {s : Set ℝ} (compact : IsCompact s) (ne : s.Nonempty)
    {P U W : ℝ → ℝ} (hp : ContinuousOn P s) (hu : ContinuousOn U s)
    (hw : ContinuousOn W s) (pu : ∀ x ∈ s, 0 < U x) (pw : ∀ x ∈ s, 0 < W x)
    (a : ∀ x ∈ s, P x ≤ U x) (b : ∀ x ∈ s, P x ≤ W x)
    {w : ℝ} (lo : 0 < w) (hi : w < 1) :
    (∃ t : ℝ, t < 1 ∧ ∀ x ∈ s, P x ≤ t * blend w (U x) (W x)) ↔
    ¬ ∃ x ∈ s, P x = U x ∧ P x = W x := by
  let f := fun x => blend w (U x) (W x)
  have pos : ∀ x ∈ s, 0 < f x := fun x h => positive lo hi (pu x h) (pw x h)
  constructor
  · rintro ⟨t,ht,all⟩ ⟨x,hx,h⟩
    have e : P x = f x := (equality lo hi (a x hx) (b x hx)).mpr h
    exact (not_lt.mpr (all x hx)) ((mul_lt_of_lt_one_left (pos x hx) ht).trans_eq e.symm)
  · intro separate
    have cont : ContinuousOn f s :=
      (continuousOn_const.mul hu).add (continuousOn_const.mul hw)
    obtain ⟨x,hx,maximal⟩ := compact.exists_isMaxOn ne
      (hp.div cont (fun y hy => (pos y hy).ne'))
    refine ⟨P x / f x, (div_lt_one (pos x hx)).mpr ?_, fun y hy => ?_⟩
    · refine lt_of_le_of_ne (control lo hi (a x hx) (b x hx)) fun h => ?_
      exact separate ⟨x,hx,(equality lo hi (a x hx) (b x hx)).mp h⟩
    · exact (div_le_iff₀ (pos y hy)).mp (maximal hy)

/-- A sufficient lower bound for the normalized deficit at a point. -/
theorem slack {w u v p k e : ℝ} (a : p ≤ u) (b : p ≤ v) (hk : 0 ≤ k)
    (left : k ≤ w) (right : k ≤ 1-w)
    (margin : e * blend w u v ≤ u-p+(v-p)) :
    p ≤ (1-k*e)*blend w u v := by
  have h := mul_le_mul_of_nonneg_left margin hk
  unfold blend at *
  linarith [mul_nonneg (sub_nonneg.mpr right) (sub_nonneg.mpr a),
    mul_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr b)]

/-- Envelope identity along a moving stationary point. The three derivatives
below are already pulled back to the coefficient path. -/
theorem envelope {f g h u v : ℝ → ℝ} {df dg dh du dv t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) (hh : HasDerivAt h dh t)
    (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t)
    (stationary : df + u t*dg + v t*dh = 0) :
    HasDerivAt (fun s => f s + u s*g s + v s*h s) (du*g t + dv*h t) t := by
  convert (hf.add (hu.mul hg)).add (hv.mul hh) using 1
  linarith

/-- Differentiating a relaxed slope R(x,t(x)) = 0 along the branch. -/
theorem turning {k force dt : ℝ} (neg : force < 0) (h : k+force*dt=0) :
    dt = -k/force ∧ (0 < dt ↔ 0 < k) ∧ (dt = 0 ↔ k = 0) := by
  have e : dt = -k/force := (eq_div_iff neg.ne).mpr (by linarith)
  refine ⟨e,?_,?_⟩
  · rw [e,lt_div_iff_of_neg neg]
    simp
  · rw [e,div_eq_zero_iff]
    simp [neg.ne]

/-- Differentiating the critical condition in the null direction at a fold. -/
theorem sensitivity {w b c t dt : ℝ} (neg : blend w b c < 0)
    (h : b*((1-w)*dt-t) + c*(w*dt+t) = 0) :
    dt = -t*(c-b)/blend w b c := by
  apply (eq_div_iff neg.ne).mpr
  unfold blend
  linear_combination h

def cubic (a b x : ℝ) := a*x-b*x^3/6

/-- Exact spacing and barrier for the cubic normal form, prior to higher orders. -/
theorem normal {a b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (root : b*r^2=2*a) :
    HasDerivAt (cubic a b) 0 r ∧ HasDerivAt (cubic a b) 0 (-r) ∧
    cubic a b r - cubic a b (-r) = (4/3)*a*r ∧ 0 < cubic a b r - cubic a b (-r) := by
  have ha : 0 < a := by linarith [mul_pos hb (sq_pos_of_pos hr)]
  have dif (x : ℝ) (e : b*x^2=2*a) : HasDerivAt (cubic a b) 0 x := by
    unfold cubic
    convert ((hasDerivAt_id' x).const_mul a).sub
      ((((hasDerivAt_id' x).pow 3).const_mul b).div_const 6) using 1
    norm_num
    linarith
  have gap : cubic a b r - cubic a b (-r) = (4/3)*a*r := by
    unfold cubic
    linear_combination (-r/3)*root
  exact ⟨dif r root,dif (-r) (by simpa only [neg_sq] using root),gap, by rw [gap]; positivity⟩

end Barrier
