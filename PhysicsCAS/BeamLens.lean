module

public import PhysicsCAS.BeamClock

/-! Pull every affine ray back to optical time. A conserved Wronskian expresses its displacement in terms of a single positive profile. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse (State Ray Mat Transfer Within)

variable {m c : ℝ} {w r p b v : ℝ → ℝ} {u : ℝ ≃o ℝ} {x : ℝ → State}

structure Gauge (w b v : ℝ → ℝ) (c : ℝ) (u : ℝ ≃o ℝ) : Prop where
  base : Start w b v
  time : Clock b c u
  smooth : ContDiff ℝ ∞ b
  lower : ∀ s, 1≤b s

theorem gauge (r : ContDiff ℝ ∞ w) (loc : Within w) (p : ∀ t, 0≤w t) :
    ∃ b v c u, Gauge w b v c u := by
  obtain ⟨b,v,h⟩ := global r.continuous loc
  have l := h.lower r.continuous loc p
  have s := (h.smooth r).1
  obtain ⟨c,u,t⟩ := clock s l (fun _ ht => (h.early r.continuous loc ht).1)
  exact ⟨b,v,c,u,h,t,s,l⟩

def tide (b : ℝ → ℝ) (c : ℝ) (u : ℝ ≃o ℝ) (p : ℝ → ℝ) (t : ℝ) :=
  (b (u.symm t)^2/c)^2*p (u.symm t)
def wave (b : ℝ → ℝ) (c : ℝ) (u : ℝ ≃o ℝ) (E : ℝ → ℝ) (t : ℝ) :=
  b (u.symm t)^2/c*E (u.symm t)
def position (b : ℝ → ℝ) (u : ℝ ≃o ℝ) (x : ℝ → State) (s : ℝ) := b s*(x (u s)).1
def velocity (b v : ℝ → ℝ) (c : ℝ) (u : ℝ ≃o ℝ) (x : ℝ → State) (s : ℝ) :=
  v s*(x (u s)).1+(c/b s)*(x (u s)).2

namespace Gauge
variable (h : Gauge w b v c u)
include h

theorem pos (s) : 0<b s := zero_lt_one.trans_le (h.lower s)

theorem tideSmooth (k : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (tide b c u p) := by
  have := h.smooth
  have := h.time.back
  unfold tide
  fun_prop

theorem waveSmooth (k : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (wave b c u p) := by
  have := h.smooth
  have := h.time.back
  unfold wave
  fun_prop

theorem jets (q : Ray (tide b c u p) 4 x) {s : ℝ} (hs : s ∈ Icc 0 1) :
    HasDerivAt (position b u x) (velocity b v c u x s) s ∧
    HasDerivAt (velocity b v c u x) ((w s-p s)*position b u x s) s := by
  have i := (h.time.cuts s).mpr hs
  have dx := (q.pos _ i).comp s (h.time.rate s hs)
  have dv := (q.vel _ i).comp s (h.time.rate s hs)
  have z := h.pos s
  have k := h.time.pos
  constructor
  · convert (h.base.pos s).fun_mul dx using 1
    · rfl
    simp only [velocity,Function.comp_apply]
    field_simp
  convert ((h.base.vel s).fun_mul dx).fun_add
    (((hasDerivAt_const s c).div (h.base.pos s) z.ne').fun_mul dv) using 1
  · rfl
  simp only [position,Function.comp_apply,Pi.div_apply,tide,OrderIso.symm_apply_apply]
  field_simp
  ring

theorem wronskian (a : Channel w p r m) (q : Ray (tide b c u p) 4 x)
    {s : ℝ} (hs : s ∈ Icc 0 1) :
    r s*velocity b v c u x s-deriv r s*position b u x s=c*(x 0).2 := by
  let W := fun s => r s*velocity b v c u x s-deriv r s*position b u x s
  have j (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt W 0 t := by
    obtain ⟨l,k⟩ := h.jets q ht
    convert (((diff a.smooth t).hasDerivAt).fun_mul k).fun_sub
        ((a.jacobi t).fun_mul l) using 1
    ring
  obtain ⟨l,k⟩ := a.flat 0 (.inl le_rfl)
  have eq := Pulse.fixed j hs
  simpa only [W,l,k,zero_mul,sub_zero,one_mul,velocity,h.time.init,h.base.init,h.base.rest,
    zero_add,div_one] using eq

theorem travel (a : Channel w p r m) (q : Ray (tide b c u p) 4 x)
    {s : ℝ} (hs : s ∈ Icc 0 1) :
    position b u x s/r s=(x 0).1+c*(x 0).2*length r s := by
  have l : Continuous (fun t => 1/r t^2) := continuous_const.div (a.smooth.continuous.pow 2)
    (fun t => pow_ne_zero _ (a.positive t).ne')
  have j (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun z => position b u x z/r z-c*(x 0).2*length r z) 0 t := by
    have u1 := (h.jets q ht).1.div (diff a.smooth t).hasDerivAt (a.positive t).ne'
    convert u1.fun_sub ((primJet l t).const_mul (c*(x 0).2)) using 1
    · rfl
    rw [←h.wronskian a q ht]
    ring
  have eq := Pulse.fixed j hs
  have f : position b u x 0=(x 0).1 := by simp [position,h.base.init,h.time.init]
  rw [f,(a.flat 0 (.inl le_rfl)).1,div_one,length,prim0,mul_zero,sub_zero] at eq
  unfold length
  linarith

end Gauge
end Beam
