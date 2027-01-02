module

public import PhysicsCAS.BeamWeak
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.MeanValue

/-! Uniformly small tidal profiles have a positive parallel beam, even after inserting flat gaps on either side. Rolle's theorem then rules out all conjugate pairs. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse (State Ray)

variable {p : ℝ → ℝ}

theorem excursion {f g : ℝ → ℝ} {A : ℝ}
    (j : ∀ s ∈ Icc (0:ℝ) 4, HasDerivAt f (g s) s)
    (a : 0≤A) (h : ∀ s ∈ Icc (0:ℝ) 4, |g s|≤A) {s : ℝ} (hs : s ∈ Icc 0 4) :
    |f s-f 0|≤4*A := by
  have l := norm_image_sub_le_of_norm_deriv_le_segment' (f:=f) (f':=g)
    (a:=0) (b:=4) (C:=A) (fun t ht => (j t ht).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact h t (Ico_subset_Icc_self ht)) s hs
  rw [sub_zero,Real.norm_eq_abs] at l
  exact l.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hs.2 a)

theorem smallParallel (r : Continuous p) (q : ∀ t, |p t|≤1/64) : PositiveRay p := by
  obtain ⟨x,i,h⟩ := Pulse.existsRay r (by norm_num : (0:ℝ)≤4) (1,0)
  refine ⟨x,h,i,?_⟩
  have c : ContinuousOn (fun s => |(x s).1|) (Icc (0:ℝ) 4) :=
    fun s hs => (h.pos s hs).continuousAt.abs.continuousWithinAt
  obtain ⟨z,hz,m⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0:ℝ)≤4)) c
  let A := |(x z).1|
  have a : 0≤A := abs_nonneg _
  have u (s) (hs : s ∈ Icc (0:ℝ) 4) : |-p s*(x s).1|≤1/64*A := by
    rw [abs_mul,abs_neg]
    exact mul_le_mul (q s) (isMaxOn_iff.mp m s hs) (abs_nonneg _) (by norm_num)
  have v (s) (hs : s ∈ Icc (0:ℝ) 4) : |(x s).2|≤4*(1/64*A) := by
    simpa [i] using excursion h.vel (by positivity : (0:ℝ)≤1/64*A) u hs
  have w (s) (hs : s ∈ Icc (0:ℝ) 4) : |(x s).1-1|≤4*(4*(1/64*A)) := by
    simpa [i] using excursion h.pos (by positivity : (0:ℝ)≤4*(1/64*A)) v hs
  intro t ht
  have l := (abs_sub_abs_le_abs_sub (x z).1 1).trans (w z hz)
  rw [abs_one] at l
  change A-1≤_ at l
  linarith [(abs_le.mp (w t ht)).1]

theorem noConjugate (h : PositiveRay p) : NoPair p := by
  obtain ⟨y,r,i,l⟩ := h
  intro x q s hs t ht lt z w
  let a := fun u => (x u).1/(y u).1
  let C := (x 0).2
  have j (u) (hu : u ∈ Icc (0:ℝ) 4) : HasDerivAt a (C/(y u).1^2) u := by
    have k := Pulse.wronskian r q hu
    rw [i] at k
    simp only [Pulse.wr,one_mul,zero_mul,sub_zero] at k
    convert (q.pos u hu).div (r.pos u hu) (l u hu).ne' using 1
    unfold C
    rw [←k]
    ring
  have d := Icc_subset_Icc hs.1 ht.2
  have c : ContinuousOn a (Icc s t) :=
    fun u hu => (j u (d hu)).continuousAt.continuousWithinAt
  obtain ⟨b,hb,eq⟩ := exists_hasDerivAt_eq_zero (f':=fun u => C/(y u).1^2)
    lt c (by simp [a,z,w]) (fun u hu => j u (d (Ioo_subset_Icc_self hu)))
  have zero := (div_eq_zero_iff.mp eq).resolve_right
    (pow_ne_zero 2 (l b (d (Ioo_subset_Icc_self hb))).ne')
  have y0 := Pulse.fixed (g:=a) (fun u hu => by simpa only [zero,zero_div] using j u hu) hs
  simp [a,z,i] at y0
  exact Prod.ext y0.symm zero

end Beam
