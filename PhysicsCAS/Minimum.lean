module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! A local certificate independent of the choice of potential and coordinates.

On a compact ball one needs the Taylor lower estimate from the centre
and a chord estimate (both follow from the same Hessian lower bound).
All discretisation errors and derivative bounds are external inputs.
-/
@[expose] public section
noncomputable section
namespace Minimum
open Set
set_option maxHeartbeats 1800000

variable {E : Type*} [MetricSpace E] {S : Set E} {f : E → ℝ} {m : ℝ}

def Chords (f : E → ℝ) (S : Set E) (m : ℝ) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ t : ℝ, 0 < t → t < 1 →
    ∃ x ∈ S, f x ≤ (1-t)*f a + t*f b - m*t*(1-t)*(dist a b)^2/2

theorem growth (ch : Chords f S m) (hm : 0 < m) {a : E} (ha : a ∈ S)
    (best : IsMinOn f S a) (b : E) (hb : b ∈ S) :
    f a + m*(dist a b)^2/2 ≤ f b := by
  let k := m*(dist a b)^2/2
  have hk : 0 ≤ k := by unfold k; positivity
  let g := f a+k-f b
  by_contra! bad
  have hg : 0 < g := sub_pos.mpr bad
  let t := min (1/2 : ℝ) (g/(1+k))
  have pos : 0 < t := lt_min (by norm_num) (by positivity)
  have lt : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have gap := (le_div_iff₀ (by positivity : 0 < 1+k)).mp
    (show t ≤ g/(1+k) from min_le_right _ _)
  have strict : 0 < t*(g-t*k) := mul_pos pos (by linarith)
  obtain ⟨x,hx,h⟩ := ch a ha b hb t pos lt
  unfold g k at strict
  linarith only [strict,h,show f a ≤ f x from best hx]

theorem interval {v w g r : ℝ} (hm : 0 < m)
    (lower : v - g*r + m*r^2/2 ≤ w) : v - g^2/(2*m) ≤ w := by
  rw [sub_le_comm]
  apply (le_div_iff₀ (by positivity : 0<2*m)).mpr
  linarith only [mul_le_mul_of_nonneg_right lower hm.le,sq_nonneg (m*r-g)]

/-- The minimizer lies strictly inside the radius r. The energy
and displacement also have quantitative a posteriori bounds. -/
theorem isolate (compact : IsCompact S) (cont : ContinuousOn f S)
    (ch : Chords f S m) {c : E} (hc : c ∈ S)
    {g r : ℝ} (hm : 0 < m) (hg : 0 ≤ g) (room : g < m*r)
    (lower : ∀ x ∈ S, f c - g*dist x c + m*(dist x c)^2/2 ≤ f x) :
    ∃ a ∈ S, dist a c < r ∧ dist a c ≤ g/m ∧
      f c - g^2/(2*m) ≤ f a ∧ f a ≤ f c ∧
      (∀ b ∈ S, b ≠ a → f a < f b) := by
  obtain ⟨a,ha,h⟩ := compact.exists_isMinOn ⟨c,hc⟩ cont
  have bound := lower a ha
  have min := growth ch hm ha h
  have small : dist a c ≤ g/m := by
    apply (le_div_iff₀ hm).mpr
    by_contra! bad
    have pos : 0 < dist a c := by
      by_contra! hn
      linarith [mul_nonpos_of_nonpos_of_nonneg hn hm.le]
    linarith only [bound,min c hc,mul_lt_mul_of_pos_right bad pos]
  have le : g/m < r := (div_lt_iff₀ hm).mpr (by linarith)
  refine ⟨a,ha,small.trans_lt le,small,interval hm bound,h hc,?_⟩
  intro b hb ne
  have hd : 0 < dist a b := dist_pos.mpr (Ne.symm ne)
  linarith only [min b hb,mul_pos hm (sq_pos_of_pos hd)]

theorem transverse {v a b w : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hw : w ≠ 0) :
    v < v + a*w^2/2 + b*w^4 := by
  linarith [mul_pos ha (sq_pos_of_ne_zero hw),mul_nonneg hb (show 0 ≤ w^4 by positivity)]

end Minimum
