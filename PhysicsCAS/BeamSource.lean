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

/-- Pointwise conditions needed to realize the signed Maxwell field. -/
structure Regular (n e a : ℝ) (g : ℝ → ℝ) : Prop where
  size : 0<e
  positive : ∀ s, 0<cover g e a s
  valid : ∀ s, 0<factor g n e a s

theorem Budget.regular (b : Budget n e d) (h : Gate n f g) (k : a ∈ Icc 0 d) :
    Regular n e a g :=
  ⟨b.size,b.positive h k,fun s => (factorBound b h k s).1⟩

namespace Regular
variable (b : Regular n e a g)
include b

theorem sourceSmooth (h : Gate n f g) :
    ContDiff ℝ ∞ (source f g n e a) := by
  have hn : 0<n := by linarith [h.wide]
  have c : ContDiff ℝ ∞ (factor g n e a) := by
    exact contDiff_const.add ((contDiff_const.mul (next (next h.gs))).div
      (contDiff_const.mul (coverSmooth h.gs e a)) (fun t =>
        mul_ne_zero (pow_ne_zero 2 hn.ne') (b.positive t).ne'))
  exact (contDiff_const.mul (next h.fs)).mul
    (c.sqrt fun t => (b.valid _).ne')

theorem sourceLive (h : Gate n f g) :
    source f g n e a (1/2/n) ≠ 0 := by
  rw [source,h.peak]
  exact mul_ne_zero (mul_ne_zero b.size.ne' (by linarith [h.wide]))
    (sqrt_ne_zero'.mpr (b.valid _))

end Regular

theorem squared (f : ℝ → ℝ) {s : ℝ} (k : 0≤factor g n e a s) :
    source f g n e a s ^ 2 = weight f e s * factor g n e a s := by
  rw [source,mul_pow,sq_sqrt k]
  rfl

theorem nonnegativeBalance (h : Gate n f g) {s : ℝ} (p : 0<cover g e a s)
    (k : 0≤factor g n e a s) :
    (weight f e s-source f g n e a s ^ 2)*cover g e a s=
      -(a*e^2*deriv (deriv g) s) := by
  rw [squared f k,factor,weight]
  by_cases z : deriv (deriv g) s=0
  · rw [z]; ring
  rw [h.active s z]
  have hn : 0<n := by linarith [h.wide]
  field_simp
  ring

theorem Regular.balance (b : Regular n e a g) (h : Gate n f g) (s : ℝ) :
    (weight f e s-source f g n e a s ^ 2)*cover g e a s=
      -(a*e^2*deriv (deriv g) s) :=
  nonnegativeBalance h (b.positive s) (b.valid s).le

theorem sourceSmooth (b : Budget n e d) (h : Gate n f g) (k : a ∈ Icc 0 d) :
    ContDiff ℝ ∞ (source f g n e a) :=
  (b.regular h k).sourceSmooth h

theorem sourceLive (b : Budget n e d) (h : Gate n f g) (k : a ∈ Icc 0 d) :
    source f g n e a (1/2/n) ≠ 0 :=
  (b.regular h k).sourceLive h

theorem sourceSquare (b : Budget n e d) (h : Gate n f g) (k : a ∈ Icc 0 d) (s : ℝ) :
    source f g n e a s ^ 2 = weight f e s * factor g n e a s :=
  squared f (factorBound b h k s).1.le

theorem balance (b : Budget n e d) (h : Gate n f g) (k : a ∈ Icc 0 d) (s : ℝ) :
    (weight f e s-source f g n e a s ^ 2)*cover g e a s=
      -(a*e^2*deriv (deriv g) s) :=
  (b.regular h k).balance h s

end Beam
