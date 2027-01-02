module

public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Recover a tidal coefficient from the displacement at a beam vertex.
Scalar arguments work componentwise, including a signed, non-affine clock. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace Vertex
open Set Filter
open scoped Topology

variable {I : Set ℝ} {s : ℝ} {a l x p c : ℝ → ℝ} {m T : ℝ}

structure Clock (I : Set ℝ) (s : ℝ) (a l : ℝ → ℝ) : Prop where
  interval : Convex ℝ I
  mem : s∈I
  zero : a s=0
  rate : ∀ t∈I, HasDerivWithinAt a (l t) I t
  regular : ∀ t∈I, l t ≠ 0
  unique : ∀ t∈I, t ≠ s → a t ≠ 0

/-- Integrate a leading term in a signed clock, without differentiating the rate. -/
theorem lead (h : Clock I s a l) (z : x s=0)
    (dx : ∀ t∈I, HasDerivWithinAt x (l t * p t) I t)
    (n : ℕ) (hp : Tendsto (fun t => p t / a t ^ n) (𝓝[I \ {s}] s) (𝓝 m)) :
    Tendsto (fun t => x t / a t ^ (n+1)) (𝓝[I \ {s}] s) (𝓝 (m/(n+1 : ℝ))) := by
  have d : ∀ᶠ t in 𝓝[I \ {s}] s, t∈I ∧ t≠s := self_mem_nhdsWithin
  have f : Tendsto x (𝓝[I \ {s}] s) (𝓝 0) := by
    rw [←z]
    exact ((dx s h.mem).continuousWithinAt.mono sdiff_subset).tendsto
  have g : Tendsto (fun t => a t^(n+1)) (𝓝[I \ {s}] s) (𝓝 0) := by
    simpa only [h.zero,zero_pow (Nat.succ_ne_zero n)] using
      (((h.rate s h.mem).continuousWithinAt.mono (show I \ {s} ⊆ I from sdiff_subset)).tendsto.pow (n+1))
  refine HasDerivWithinAt.lhopital_zero_nhdsWithin_convex
    (f':=fun t => l t * p t)
    (g':=fun t => ((n+1:ℕ) : ℝ) * a t^n * l t) h.interval
    (d.mono fun t ht => (dx t ht.1).mono sdiff_subset)
    (d.mono fun t ht => ((h.rate t ht.1).pow (n+1)).mono sdiff_subset) ?_ f g ?_
  · filter_upwards [d] with t ht
    exact mul_ne_zero (mul_ne_zero (by positivity)
      (pow_ne_zero _ (h.unique t ht.1 ht.2))) (h.regular t ht.1)
  apply (hp.div_const _).congr'
  filter_upwards [d] with t ht
  have v := h.regular t ht.1
  have b := h.unique t ht.1 ht.2
  push_cast
  field_simp

/-- One entry of the Jacobi equation. Here c is the matching entry of T times D. -/
structure Ray (I : Set ℝ) (s m : ℝ) (l x p c : ℝ → ℝ) : Prop where
  x₀ : x s=0
  p₀ : p s=m
  dx : ∀ t∈I, HasDerivWithinAt x (l t*p t) I t
  dp : ∀ t∈I, HasDerivWithinAt p (l t*(-c t)) I t

theorem first (h : Clock I s a l) (r : Ray I s m l x p c) :
    Tendsto (fun t => x t / a t) (𝓝[I \ {s}] s) (𝓝 m) := by
  have v := ((r.dp s h.mem).continuousWithinAt.mono
    (show I \ {s} ⊆ I from sdiff_subset)).tendsto
  have w := lead h r.x₀ r.dx 0 (m:=m) (by simpa only [pow_zero,div_one,r.p₀] using v)
  simpa using w

def read (m b y : ℝ) := 6*(b*m-y)/b^3

theorem cubic (h : Clock I s a l) (r : Ray I s m l x p c)
    (q : Tendsto (fun t => c t/a t) (𝓝[I \ {s}] s) (𝓝 T)) :
    Tendsto (fun t => read m (a t) (x t)) (𝓝[I \ {s}] s) (𝓝 T) := by
  have fp : ∀ t∈I, HasDerivWithinAt (fun t => m-p t) (l t*c t) I t := by
    intro t ht
    simpa only [mul_neg,neg_neg] using (r.dp t ht).const_sub m
  have g := lead h (x:=fun t => m-p t) (by simp [r.p₀]) fp 1
    (m:=T) (by simpa only [pow_one] using q)
  have fx : ∀ t∈I, HasDerivWithinAt (fun t => a t*m-x t) (l t*(m-p t)) I t := by
    intro t ht
    rw [mul_sub]
    exact ((h.rate t ht).mul_const m).sub (r.dx t ht)
  have b := lead h (x:=fun t => a t*m-x t) (by simp [r.x₀,h.zero]) fx 2 g
  have v := b.const_mul 6
  norm_num at v
  simpa only [read, mul_div_assoc,show 6*(T/2/3)=T by ring] using v

end Vertex
