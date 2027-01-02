module

public import PhysicsCAS.BeamBounds

/-! Solve the matching condition by varying the electromagnetic radius. There is exactly one tuning in the certified interval. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

variable {n e d a : ℝ} {f g : ℝ → ℝ}

def output (g : ℝ → ℝ) (e a : ℝ) := prim (lens g e a) 1

theorem outputZero (g : ℝ → ℝ) (e : ℝ) : output g e 0=1 := by
  simp [output,prim,lens,cover]

theorem Gate.lensCont (h : Gate n f g) (p : ∀ t, 0<cover g e a t) : Continuous (lens g e a) := by
  have r : Continuous (cover g e a) := by have := h.gs.continuous; unfold cover; fun_prop
  exact continuous_const.div (r.pow 2) (fun s => pow_ne_zero _ (p s).ne')

theorem Gate.outputCont (h : Gate n f g)
    (p : ∀ y ∈ Icc (0:ℝ) d, ∀ t, 0<cover g e y t) :
    ContinuousOn (output g e) (Icc 0 d) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have c := h.gs.continuous
  have g1 : Continuous (fun t : (Icc (0:ℝ) d) × ℝ => cover g e t.1 t.2) := by
    unfold cover
    fun_prop
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun a : Icc (0:ℝ) d => lens g e a) ?_ continuous_const
  exact continuous_const.div (g1.pow 2)
    (fun z => pow_ne_zero _ (p _ z.1.property z.2).ne')

theorem Gate.increasing (h : Gate n f g) (he : 0<e)
    (ok : ∀ y ∈ Icc (0:ℝ) d, ∀ t, 0<cover g e y t) :
    StrictMonoOn (output g e) (Icc 0 d) := by
  intro x hx y hy hxy
  have l (t : ℝ) : cover g e y t≤cover g e x t := by
    unfold cover
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hxy.le (sq_nonneg _)) (h.unit t).1) _
  refine primStrict (h.lensCont (ok _ hx)) (h.lensCont (ok _ hy)) ?_ ?_
  · intro t _
    exact one_div_le_one_div_of_le (pow_pos (ok _ hy t) _)
      (pow_le_pow_left₀ (ok _ hy t).le (l t) _)
  · have hn : 0<n := by linarith [h.wide]
    have a : 1/n ≤ 1/2 := by rw [div_le_iff₀ hn]; linarith [h.wide]
    have p := (h.middle (1/2) ⟨a,by linarith⟩).2
    have q : cover g e y (1/2)<cover g e x (1/2) :=
      sub_lt_sub_left (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right hxy (pow_pos he 2)) (by linarith : 0<g (1/2))) _
    exact ⟨1/2,by constructor <;> norm_num,one_div_lt_one_div_of_lt (pow_pos (ok _ hy _) _)
      (pow_lt_pow_left₀ q (ok _ hy _).le (by decide : (2:ℕ)≠0))⟩

theorem Budget.outputCont (b : Budget n e d) (h : Gate n f g) :
    ContinuousOn (output g e) (Icc 0 d) :=
  h.outputCont (fun _ k => b.positive h k)

theorem Budget.strict (b : Budget n e d) (h : Gate n f g) :
    StrictMonoOn (output g e) (Icc 0 d) :=
  h.increasing b.size (fun _ k => b.positive h k)

theorem Gate.nonzero (h : Gate n f g) : ∃ t ∈ Icc (0:ℝ) 1, f t≠0 := by
  by_contra! z
  have j : f=fun _ => 0 := by
    funext s
    by_cases a : s ∈ Icc (0:ℝ) 1
    · exact z s a
    exact h.localized.1 s (by rw [mem_Icc,not_and_or] at a; rcases a with a|a
                              · left; linarith
                              · right; linarith)
  have v := h.peak
  rw [j,deriv_const] at v
  linarith [h.wide]

theorem Gate.gain (h : Gate n f g) (he : 0<e) : 1<prim (mean f e) 1 := by
  have q : prim (fun _ => (1:ℝ)) 1=1 := by simp [prim]
  have p : prim (fun _ => (1:ℝ)) 1<prim (mean f e) 1 := by
    refine primStrict continuous_const (h.meanCont e) (fun s _ => one_le_cosh _) ?_
    obtain ⟨s,hs,k⟩ := h.nonzero
    exact ⟨s,hs,one_lt_cosh.mpr (mul_ne_zero (mul_ne_zero (by norm_num) he.ne') k)⟩
  exact q.symm.trans_lt p

theorem tune (b : Budget n e d) (h : Gate n f g) :
    ∃! a, a ∈ Ioc (0:ℝ) d ∧ output g e a=prim (mean f e) 1 := by
  have u : prim (mean f e) 1 ∈ Icc (output g e 0) (output g e d) :=
    ⟨(outputZero g e).le.trans (h.gain b.size).le,(b.upper h).trans (b.lower h)⟩
  obtain ⟨a,ha,k⟩ := intermediate_value_Icc b.pos.le (b.outputCont h) u
  have p : 0<a := by
    rcases ha.1.eq_or_lt with t|t
    · rw [←t,outputZero] at k
      exact ((h.gain b.size).ne k).elim
    exact t
  exact ⟨a,⟨⟨p,ha.2⟩,k⟩,fun x w =>
    (b.strict h).injOn (Ioc_subset_Icc_self w.1) ha (w.2.trans k.symm)⟩

theorem budgets {n e : ℝ} (he : 0<e) (h : e≤1) :
    (∃ d, Budget n e d) ↔ 34+2*e^2<n := by
  constructor
  · rintro ⟨d,b⟩
    by_contra! k
    have p := mul_le_mul_of_nonneg_left k b.pos.le
    linarith [b.safe,b.span]
  intro k
  have t : 0<n-2 := by nlinarith [sq_nonneg e]
  refine ⟨2/(n-2),by nlinarith [sq_nonneg e],he,h,by positivity,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_lt_iff₀ t]
    linarith
  · rw [div_mul_cancel₀ _ t.ne']

end Beam
