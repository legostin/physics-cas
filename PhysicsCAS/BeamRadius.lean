module

public import PhysicsCAS.BeamStep

/-! Solve b'' = W b with unit initial radius, zero initial velocity and a smooth compactly supported nonnegative W. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse (Within)

variable {w b v : ℝ → ℝ}

structure Start (w b v : ℝ → ℝ) : Prop where
  init : b 0=1
  rest : v 0=0
  pos : ∀ t, HasDerivAt b (v t) t
  vel : ∀ t, HasDerivAt v (w t*b t) t

theorem global (hw : Continuous w) (loc : Within w) : ∃ b v, Start w b v := by
  obtain ⟨y,h,i,m⟩ := Pulse.rays (p:=fun s => -w s) hw.neg zero_le_one (1,0)
  have e : Pulse.Ray (fun s => -w s) 1 (y 1) := by
    simpa only [show Pulse.scale (fun s => -w s) 1=(fun s => -w s) by funext t; simp [Pulse.scale]]
      using m 1 (right_mem_Icc.mpr zero_le_one)
  let g := fun t => w t * (y 1 t).1
  have c : Continuous g := hw.mul
    (h.comp (show Continuous fun t : ℝ => ((1:ℝ),t) by fun_prop)).fst
  let v := prim g
  have j (t) : HasDerivAt v (g t) t := primJet c t
  let b := fun t => 1 + prim v t
  have k (t) : HasDerivAt b (v t) t :=
    (primJet (continuous_iff_continuousAt.mpr fun s => (j s).continuousAt) t).const_add 1
  have vv (t) (ht : t ∈ Icc (0:ℝ) 1) : v t=(y 1 t).2 := by
    have p (s) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt (fun u => v u-(y 1 u).2) 0 s := by
      simpa only [sub_self] using (j s).fun_sub (show HasDerivAt (fun u => (y 1 u).2)
        (g s) s by simpa [g] using e.vel s hs)
    have r := Pulse.fixed p ht
    simpa [v,prim0,i,sub_eq_zero] using r
  have bb (t) (ht : t ∈ Icc (0:ℝ) 1) : b t=(y 1 t).1 := by
    have p (s) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt (fun u => b u-(y 1 u).1) 0 s := by
      simpa only [vv s hs,sub_self] using (k s).fun_sub (e.pos s hs)
    have r := Pulse.fixed p ht
    simpa [b,prim0,i,sub_eq_zero] using r
  refine ⟨b,v,by simp [b,prim0],prim0 _,k,?_⟩
  intro t
  have r : w t*b t=g t := by
    by_cases a : t ∈ Icc (0:ℝ) 1
    · rw [bb t a]
    rw [mem_Icc,not_and_or] at a
    have z := loc t (by rcases a with a|a <;> [left; right] <;> linarith)
    simp [g,z]
  rw [r]
  exact j t

theorem Start.smooth (h : Start w b v) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ v := by
  have l : Differentiable ℝ b := fun s => (h.pos s).differentiableAt
  have r : Differentiable ℝ v := fun s => (h.vel s).differentiableAt
  have j : deriv b=v := funext fun s => (h.pos s).deriv
  have k : deriv v=fun s => w s*b s := funext fun s => (h.vel s).deriv
  have p (n : ℕ) : ContDiff ℝ n b ∧ ContDiff ℝ n v := by
    induction n with
    | zero => simp [contDiff_zero,l.continuous,r.continuous]
    | succ n ih =>
      rw [Nat.cast_succ]
      constructor
      · rw [contDiff_succ_iff_deriv,j]
        exact ⟨l,by simp,ih.2⟩
      rw [contDiff_succ_iff_deriv,k]
      exact ⟨r,by simp,(contDiff_infty.mp hw n).mul ih.1⟩
  exact ⟨contDiff_infty.mpr fun n => (p n).1,contDiff_infty.mpr fun n => (p n).2⟩

theorem Start.early (h : Start w b v) (hw : Continuous w) (loc : Within w) {t : ℝ} (ht : t≤0) :
    b t=1 ∧ v t=0 := by
  have u : Continuous v := continuous_iff_continuousAt.mpr fun s => (h.vel s).continuousAt
  have j : Continuous (fun s => w s*b s) := by
    exact hw.mul (continuous_iff_continuousAt.mpr fun s => (h.pos s).continuousAt)
  have p (s : ℝ) (hs : s≤0) : v s=0 := by
    have g := evalPrim j h.vel s
    rw [h.rest,sub_zero,Beam.early (fun t m => by rw [loc t (.inl m),zero_mul]) hs] at g
    exact g.symm
  have g := evalPrim u h.pos t
  rw [h.init,Beam.early p ht] at g
  exact ⟨by linarith,p t ht⟩

theorem Start.lower (h : Start w b v) (hw : Continuous w) (loc : Within w)
    (p : ∀ s, 0≤w s) (s : ℝ) : 1≤b s := by
  by_cases a : s≤0
  · exact (h.early hw loc a).1.ge
  have m : Monotone (fun t => b t*v t) := by
    have j (t) := (h.pos t).fun_mul (h.vel t)
    apply monotone_of_deriv_nonneg (fun t => (j t).differentiableAt)
    intro t
    rw [(j t).deriv]
    nlinarith [mul_nonneg (p t) (sq_nonneg (b t)),sq_nonneg (v t)]
  have u (t) : 0≤b t*v t := by
    rcases le_total t 0 with l|l
    · rw [(h.early hw loc l).2,mul_zero]
    have j := m l
    simpa [h.rest] using j
  have k : Monotone (fun t => b t^2) := by
    have j (t) := (h.pos t).fun_pow 2
    apply monotone_of_deriv_nonneg (fun t => (j t).differentiableAt)
    intro t
    rw [(j t).deriv]
    norm_num
    linarith [u t]
  have y (x) (hx : 0≤x) : 1≤b x^2 := by simpa [h.init] using k hx
  have a0 := (not_le.mp a).le
  by_contra! r
  have c : Continuous b := continuous_iff_continuousAt.mpr fun s => (h.pos s).continuousAt
  obtain ⟨t,ht,l⟩ := intermediate_value_Icc' a0 c.continuousOn
    (show 0 ∈ Icc (b s) (b 0) from ⟨by nlinarith [y s a0],by rw [h.init]; norm_num⟩)
  have e := y t ht.1
  rw [l] at e
  norm_num at e

end Beam
