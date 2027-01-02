module

public import PhysicsCAS.BeamLens

/-! Compute the full affine transfer and rule out transverse conjugate pairs anywhere in the closed slab, including its endpoints. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse (State Ray Mat Transfer)

variable {w r p b v : ℝ → ℝ} {c m : ℝ} {u : ℝ ≃o ℝ}

def matrix (B V c m : ℝ) : Mat :=
  ⟨1/B,c*m/B,-V/c,B-V*m⟩

def NoPair (p : ℝ → ℝ) :=
  ∀ {x}, Ray p 4 x → ∀ s ∈ Icc (0:ℝ) 4, ∀ t ∈ Icc (0:ℝ) 4,
    s<t → (x s).1=0 → (x t).1=0 → x 0=(0,0)

def PositiveRay (p : ℝ → ℝ) :=
  ∃ x, Ray p 4 x ∧ x 0=(1,0) ∧ ∀ s ∈ Icc (0:ℝ) 4, 0<(x s).1

structure Clear (p : ℝ → ℝ) (M : Mat) : Prop where
  effect : Transfer p 4 M
  none : NoPair p
  positive : PositiveRay p

theorem Channel.rising (a : Channel w p r m) : StrictMono (length r) := by
  have h : Continuous (fun t => 1/r t^2) := continuous_const.div (a.smooth.continuous.pow 2)
    (fun t => pow_ne_zero _ (a.positive t).ne')
  apply strictMono_of_deriv_pos
  intro t
  rw [length,(primJet h t).deriv]
  have := a.positive t
  positivity

theorem Gauge.transfer (h : Gauge w b v c u) (a : Channel w p r m) :
    Transfer (tide b c u p) 4 (matrix (b 1) (v 1) c m) := by
  have k := h.time.pos
  have j := h.pos 1
  constructor
  · unfold matrix Pulse.Mat.det
    dsimp only
    field_simp
    ring
  intro x q
  have o := right_mem_Icc.mpr (zero_le_one : (0:ℝ)≤1)
  have l := h.travel a q o
  have y := h.wronskian a q o
  obtain ⟨f,g⟩ := a.flat 1 (.inr le_rfl)
  rw [position,f,div_one,a.agree,h.time.finish] at l
  rw [f,g,one_mul,zero_mul,sub_zero,velocity,h.time.finish] at y
  have e : (x 4).1=1/b 1*(x 0).1+c*m/b 1*(x 0).2 := by
    field_simp
    linarith
  apply Prod.ext
  · exact e
  change (x 4).2= -v 1/c*(x 0).1+(b 1-v 1*m)*(x 0).2
  rw [e] at y
  field_simp at y ⊢
  linarith

theorem Gauge.unbend (h : Gauge w b v c u) (a : Channel w p r m)
    {x : ℝ → State} (q : Ray (tide b c u p) 4 x)
    {t : ℝ} (ht : t ∈ Icc 0 4) :
    b (u.symm t)*(x t).1/r (u.symm t)=(x 0).1+c*(x 0).2*length r (u.symm t) := by
  have j := h.travel a q ((h.time.cuts (u.symm t)).mp (by rw [u.apply_symm_apply]; exact ht))
  rwa [position,u.apply_symm_apply] at j

theorem Gauge.noPair (h : Gauge w b v c u) (a : Channel w p r m) :
    NoPair (tide b c u p) := by
  intro x q s hs t ht l i j
  have e := h.unbend a q hs
  have f := h.unbend a q ht
  rw [i,mul_zero,zero_div] at e
  rw [j,mul_zero,zero_div] at f
  have d := sub_pos.mpr (a.rising (u.symm.strictMono l))
  have y : c*(x 0).2*(length r (u.symm t)-length r (u.symm s))=0 := by linarith
  have k := (mul_eq_zero.mp ((mul_eq_zero.mp y).resolve_right d.ne')).resolve_left h.time.pos.ne'
  exact Prod.ext (by simp [k] at e; exact e.symm) k

theorem Gauge.positiveRay (h : Gauge w b v c u) (a : Channel w p r m)
    (hp : ContDiff ℝ ∞ p) : PositiveRay (tide b c u p) := by
  obtain ⟨x,l,q⟩ := Pulse.existsRay (h.tideSmooth hp).continuous (by norm_num : (0:ℝ)≤4) (1,0)
  refine ⟨x,q,l,?_⟩
  intro t ht
  have f := h.unbend a q ht
  simp only [l,mul_zero,zero_mul,add_zero] at f
  have r0 := a.positive (u.symm t)
  have j := (div_eq_iff r0.ne').mp f
  exact pos_of_mul_pos_right (by rw [j,one_mul]; exact r0) (h.pos _).le

theorem Gauge.clear (h : Gauge w b v c u) (a : Channel w p r m)
    (hp : ContDiff ℝ ∞ p) : Clear (tide b c u p) (matrix (b 1) (v 1) c m) :=
  ⟨h.transfer a,h.noPair a,h.positiveRay a hp⟩

end Beam
