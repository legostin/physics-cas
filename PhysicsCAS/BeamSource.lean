module

public import PhysicsCAS.BeamTune
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Construct a signed smooth Maxwell amplitude without differentiating the square root at a zero of the physical energy. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse (Within)

variable {n e d a : ℝ} {f g : ℝ → ℝ}

theorem diff (r : ContDiff ℝ ∞ f) : Differentiable ℝ f := r.differentiable (by simp)
theorem next (r : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp r).2

theorem outside (h : Within f) (r : ContDiff ℝ ∞ f) : Within (deriv f) := by
  intro t ht
  have j := (diff r t).hasDerivAt
  rcases ht with l|l
  · have m : HasDerivWithinAt f 0 (Iic t) t :=
      (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt.congr
        (fun x hx => h _ (.inl (le_trans hx l))) (h t (.inl l))
    exact (j.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t)).symm.trans
      (m.derivWithin (uniqueDiffWithinAt_Iic t))
  have m : HasDerivWithinAt f 0 (Ici t) t :=
    (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt.congr
      (fun x hx => h _ (.inr (le_trans l hx))) (h t (.inr l))
  exact (j.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)).symm.trans
    (m.derivWithin (uniqueDiffWithinAt_Ici t))

def weight (f : ℝ → ℝ) (e s : ℝ) := (e*deriv f s)^2
def strain (f : ℝ → ℝ) (e s : ℝ) := e*deriv (deriv f) s
def factor (g : ℝ → ℝ) (n e a s : ℝ) :=
  1+a*deriv (deriv g) s/(n^2*cover g e a s)
def source (f g : ℝ → ℝ) (n e a s : ℝ) :=
  e*deriv f s*√(factor g n e a s)

theorem weightSmooth (r : ContDiff ℝ ∞ f) (e : ℝ) : ContDiff ℝ ∞ (weight f e) :=
  (contDiff_const.mul (next r)).pow 2

theorem strainSmooth (r : ContDiff ℝ ∞ f) (e : ℝ) : ContDiff ℝ ∞ (strain f e) :=
  contDiff_const.mul (next (next r))

theorem coverSmooth (r : ContDiff ℝ ∞ g) (e a : ℝ) : ContDiff ℝ ∞ (cover g e a) :=
  contDiff_const.sub (contDiff_const.mul r)

theorem sourceOff (h : Gate n f g) (e a : ℝ) : Within (source f g n e a) := by
  intro t ht
  simp [source,outside h.localized.1 h.fs t ht]

theorem weightOff (h : Gate n f g) (e : ℝ) : Within (weight f e) := by
  intro t ht
  simp [weight,outside h.localized.1 h.fs t ht]

theorem strainOff (h : Gate n f g) (e : ℝ) : Within (strain f e) := by
  intro t ht
  simp [strain,outside (outside h.localized.1 h.fs) (next h.fs) t ht]

theorem factorBound (b : Budget n e d) (h : Gate n f g) (k : a ∈ Icc 0 d)
    (s : ℝ) : factor g n e a s ∈ Ioo 0 2 := by
  have hn : 0<n := by linarith [b.side]
  have u := b.positive h k s
  have w : |a*deriv (deriv g) s|<n^2*cover g e a s := by
    rw [abs_mul,abs_of_nonneg k.1]
    apply lt_of_le_of_lt (mul_le_mul k.2 (h.bend s) (abs_nonneg _) b.pos.le)
    rw [show d*(16*n^2)=n^2*(16*d) by ring]
    exact mul_lt_mul_of_pos_left (b.cushion h k s) (by positivity)
  have v : |a*deriv (deriv g) s/(n^2*cover g e a s)|<1 := by
    rw [abs_div,abs_of_pos (by positivity : 0<n^2*cover g e a s),
      div_lt_iff₀ (by positivity),one_mul]
    exact w
  rw [abs_lt] at v
  unfold factor
  constructor <;> linarith

theorem sourceSmooth (b : Budget n e d) (h : Gate n f g) (k : a ∈ Icc 0 d) :
    ContDiff ℝ ∞ (source f g n e a) := by
  have hn : 0<n := by linarith [b.side]
  have c : ContDiff ℝ ∞ (factor g n e a) := by
    exact contDiff_const.add ((contDiff_const.mul (next (next h.gs))).div
      (contDiff_const.mul (coverSmooth h.gs e a)) (fun t =>
        mul_ne_zero (pow_ne_zero 2 hn.ne') (b.positive h k t).ne'))
  exact (contDiff_const.mul (next h.fs)).mul
    (c.sqrt fun t => (factorBound b h k t).1.ne')

theorem sourceLive (b : Budget n e d) (h : Gate n f g) (k : a ∈ Icc 0 d) :
    source f g n e a (1/2/n) ≠ 0 := by
  rw [source,h.peak]
  exact mul_ne_zero (mul_ne_zero b.size.ne' (by linarith [h.wide]))
    (sqrt_ne_zero'.mpr (factorBound b h k _).1)

theorem sourceSquare (b : Budget n e d) (h : Gate n f g) (k : a ∈ Icc 0 d) (s : ℝ) :
    source f g n e a s ^ 2 = weight f e s * factor g n e a s := by
  rw [source,mul_pow,sq_sqrt (factorBound b h k _).1.le]
  rfl

theorem balance (b : Budget n e d) (h : Gate n f g) (k : a ∈ Icc 0 d) (s : ℝ) :
    (weight f e s-source f g n e a s ^ 2)*cover g e a s=
      -(a*e^2*deriv (deriv g) s) := by
  rw [sourceSquare b h k,factor,weight]
  by_cases z : deriv (deriv g) s=0
  · rw [z]; ring
  rw [h.active s z]
  have hn : 0<n := by linarith [b.side]
  have := b.positive h k s
  field_simp
  ring

end Beam
