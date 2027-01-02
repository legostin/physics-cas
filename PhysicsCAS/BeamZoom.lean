module

public import PhysicsCAS.BeamSeparation

/-! Compress a common transfer into any open gap. Flat drift propagates the equality of states to every cut outside it. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse (Ray State Mat Transfer)

def outsideGap (a b t : ℝ) := t≤a ∨ b≤t
def flat (p : ℝ → ℝ) (a b : ℝ) := ∀ t, outsideGap a b t → p t=0

structure Gap (a b : ℝ) : Prop where
  lo : 0≤a
  width : a<b
  hi : b≤4

def scale (a b : ℝ) := (b-a)/4
def atTime (a b s : ℝ) := a+scale a b*s
def localTime (a b t : ℝ) := (t-a)/scale a b
def compress (a b : ℝ) (p : ℝ → ℝ) (t : ℝ) := p (localTime a b t)/scale a b^2
def squeeze (a b : ℝ) (E : ℝ → ℝ) (t : ℝ) := E (localTime a b t)/scale a b
def rescale (d : ℝ) (x : State) : State := (x.1,d*x.2)

variable {a b : ℝ} {p q : ℝ → ℝ} {x y : ℝ → State} {M : Mat}

theorem drift (h : Ray p 4 x) (l : 0≤a) (r : b≤4) (k : a≤b)
    (z : ∀ s ∈ Icc a b, p s=0) : x b=((x a).1+(b-a)*(x a).2,(x a).2) := by
  have i (s) (hs : s ∈ Icc (0:ℝ) (b-a)) : a+s ∈ Icc (0:ℝ) 4 ∧ a+s ∈ Icc a b := by
    exact ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,⟨by linarith [hs.1],by linarith [hs.2]⟩⟩
  have j (s) (hs : s ∈ Icc (0:ℝ) (b-a)) :
      HasDerivAt (fun u => (x (a+u)).2) 0 s := by
    obtain ⟨u,w⟩ := i s hs
    simpa [Function.comp_def,z _ w] using (h.vel _ u).comp s ((hasDerivAt_id' s).const_add a)
  have v (s) (hs : s ∈ Icc (0:ℝ) (b-a)) : (x (a+s)).2=(x a).2 := by
    simpa using Pulse.fixed j hs
  have f (s) (hs : s ∈ Icc (0:ℝ) (b-a)) :
      HasDerivAt (fun u => (x (a+u)).1-u*(x a).2) 0 s := by
    simpa [Function.comp_def,v s hs] using
      ((h.pos _ (i _ hs).1).comp s ((hasDerivAt_id' s).const_add a)).fun_sub
        ((hasDerivAt_id' s).mul_const (x a).2)
  have u := right_mem_Icc.mpr (sub_nonneg.mpr k)
  have c := Pulse.fixed f u
  have t := v _ u
  simp only [add_sub_cancel,add_zero,zero_mul,sub_zero] at c t
  exact Prod.ext (by dsimp; linarith) t

namespace Gap
variable (h : Gap a b)
include h

theorem ratio : scale a b ∈ Ioc 0 1 := by
  unfold scale
  constructor <;> linarith [h.width,h.lo,h.hi]

theorem inside {s : ℝ} (hs : s ∈ Icc 0 4) : atTime a b s ∈ Icc 0 4 := by
  have l := h.ratio.1
  have r : scale a b*4=b-a := by rw [scale]; ring
  refine ⟨add_nonneg h.lo (mul_nonneg l.le hs.1),?_⟩
  unfold atTime
  linarith [h.hi,mul_le_mul_of_nonneg_left hs.2 l.le]

theorem inverse (s : ℝ) : localTime a b (atTime a b s)=s := by
  rw [localTime,atTime,add_sub_cancel_left,mul_div_cancel_left₀ _ h.ratio.1.ne']

theorem exterior {s : ℝ} (hs : outsideGap a b s) : outsideGap 0 4 (localTime a b s) := by
  rcases hs with l|l
  · left; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l) h.ratio.1.le
  right
  rw [localTime,le_div_iff₀ h.ratio.1,scale]
  linarith

theorem flat (k : Beam.flat p 0 4) : Beam.flat (compress a b p) a b := by
  intro t ht
  rw [compress,k _ (h.exterior ht),zero_div]

theorem zoom (j : Ray (compress a b p) 4 x) :
    Ray p 4 (fun s => rescale (scale a b) (x (atTime a b s))) := by
  have t (s) : HasDerivAt (atTime a b) (scale a b) s := by
    unfold atTime
    simpa only [mul_one] using (((hasDerivAt_id' s).const_mul (scale a b)).const_add a)
  have hp := h.ratio.1
  constructor
  · intro s hs
    convert (j.pos _ (h.inside hs)).comp s (t s) using 1
    · rfl
    simp [rescale,mul_comm]
  intro s hs
  convert ((j.vel _ (h.inside hs)).comp s (t s)).const_mul (scale a b) using 1
  · rfl
  rw [compress,h.inverse]
  simp only [rescale]
  field_simp

theorem cross (l : Transfer p 4 M) (j : Ray (compress a b p) 4 x) :
    rescale (scale a b) (x b)=M.run (rescale (scale a b) (x a)) := by
  have m := l.effect (h.zoom j)
  rw [show atTime a b 0=a by simp [atTime],show atTime a b 4=b by unfold atTime scale; ring] at m
  exact m

theorem same (l : Transfer p 4 M) (r : Transfer q 4 M) (i : Beam.flat p 0 4)
    (j : Beam.flat q 0 4) (u : Ray (compress a b p) 4 x) (v : Ray (compress a b q) 4 y)
    (start : x 0=y 0) {t : ℝ} (ht : t ∈ Icc 0 4) (o : outsideGap a b t) :
    x t=y t := by
  have left (s) (hs : 0≤s) (e : s≤a) : x s=y s := by
    have e4 := e.trans (h.width.le.trans h.hi)
    rw [drift u le_rfl e4 hs (fun t m => h.flat i t (.inl (m.2.trans e))),
      drift v le_rfl e4 hs (fun t m => h.flat j t (.inl (m.2.trans e))),start]
  rcases o with z|z
  · exact left t ht.1 z
  have k := h.cross l u
  rw [left a h.lo le_rfl,←h.cross r v] at k
  have l1 := congrArg Prod.fst k
  have l2 := congrArg Prod.snd k
  simp only [rescale] at l1 l2
  have f : x b=y b := Prod.ext l1 (mul_left_cancel₀ h.ratio.1.ne' l2)
  have b0 := h.lo.trans h.width.le
  rw [drift u b0 ht.2 z (fun s m => h.flat i s (.inr m.1)),
    drift v b0 ht.2 z (fun s m => h.flat j s (.inr m.1)),f]

end Gap
end Beam
