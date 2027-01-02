module

public import PhysicsCAS.BeamJacobi
public import PhysicsCAS.BeamRadius
public import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! The optical clock is a smooth order isomorphism. A smooth cutoff to unit lapse away from the slab avoids any need to invert at future infinity. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse (Within)

variable {w b v : ℝ → ℝ} {c : ℝ} {u : ℝ ≃o ℝ}

structure Clock (b : ℝ → ℝ) (c : ℝ) (u : ℝ ≃o ℝ) : Prop where
  lower : 4≤c
  init : u 0=0
  finish : u 1=4
  forward : ContDiff ℝ ∞ u
  back : ContDiff ℝ ∞ u.symm
  rate : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt u (c / b s^2) s

theorem onto {q : ℝ → ℝ} (h : Continuous q) (p : ∀ t, 0<q t)
    (j : ∀ t, t≤0 ∨ 2≤t → q t=1) : Function.Surjective (prim q) := by
  have dc : Continuous (prim q) :=
    continuous_iff_continuousAt.mpr fun t => (primJet h t).continuousAt
  have a (t : ℝ) (ht : t≤0) : prim q t=t := by
    calc
      _ = ∫ _ in (0:ℝ)..t, (1:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_comm,uIcc_of_le ht]
        exact fun s hs => j s (.inl hs.2)
      _ = t := by simp
  have k (t : ℝ) (ht : 2≤t) : prim q t=prim q 2+(t-2) := by
    rw [primAdd h 2 t]
    congr 1
    calc
      _ = ∫ _ in (2:ℝ)..t, (1:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ht]
        exact fun s hs => j s (.inr hs.1)
      _ = t-2 := by simp
  intro y
  rcases le_total y 0 with l|l
  · exact ⟨y,a y l⟩
  have z : 0≤prim q 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ => (p t).le)
  obtain ⟨t,_,r⟩ := intermediate_value_Icc (show (0:ℝ)≤2+y by linarith)
    dc.continuousOn (show y ∈ Icc (prim q 0) (prim q (2+y)) by
      rw [prim0,k _ (by linarith)];constructor <;> linarith)
  exact ⟨t,r⟩

theorem clock (hb : ContDiff ℝ ∞ b) (p : ∀ t, 1≤b t) (init : ∀ t, t≤0 → b t=1) :
    ∃ c u, Clock b c u := by
  let d := fun t => 1+smoothTransition (2-t)*(b t-1)
  have l (t) : 1≤d t :=
    le_add_of_nonneg_right (mul_nonneg (smoothTransition.nonneg _) (sub_nonneg.mpr (p t)))
  have reg : ContDiff ℝ ∞ d := by unfold d; fun_prop
  let q := fun t => 1/d t^2
  have h : ContDiff ℝ ∞ q :=
    contDiff_const.div (reg.pow 2) (fun t => pow_ne_zero _ (by linarith [l t] : d t≠0))
  have qp (t) : 0<q t := by have a : 0<d t := by linarith [l t]
                            unfold q; positivity
  have out (t) (ht : t≤0 ∨ 2≤t) : q t=1 := by
    rcases ht with a|a
    · simp [q,d,init t a]
    simp [q,d,smoothTransition.zero_of_nonpos (by linarith : 2-t≤0)]
  have pos : 0<prim q 1 := intervalIntegral.integral_pos zero_lt_one
    h.continuous.continuousOn (fun t _ => (qp t).le)
    ⟨1,right_mem_Icc.mpr zero_le_one,qp _⟩
  have hi : prim q 1≤1 := by
    have bnd (t) : q t≤1 := (div_le_one (pow_pos (by linarith [l t] : 0<d t) 2)).mpr
      (one_le_pow₀ (l t))
    have r := intervalIntegral.integral_mono_on (μ:=volume) (g:=fun _ => (1:ℝ)) zero_le_one
      (h.continuous.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (fun t _ => bnd t)
    simpa [prim] using r
  let c := 4/prim q 1
  have cp : 0<c := by unfold c; positivity
  let f := fun s => c*prim q s
  have fJet (s) : HasDerivAt f (c*q s) s := (primJet h.continuous s).const_mul c
  have fs : ContDiff ℝ ∞ f := contDiff_const.mul (primSmooth h)
  have m : StrictMono f := strictMono_of_deriv_pos
    (fun t => by rw [(fJet t).deriv]; exact mul_pos cp (qp t))
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨t,ht⟩ := onto h.continuous qp out (y/c)
    exact ⟨t,by rw [show f t=c*prim q t from rfl,ht,mul_div_cancel₀ _ cp.ne']⟩
  let u := m.orderIsoOfSurjective f sur
  have back : ContDiff ℝ ∞ u.symm := by
    rw [contDiff_iff_contDiffAt]
    intro t
    exact u.toHomeomorph.toOpenPartialHomeomorph.contDiffAt_symm_deriv
      (mul_pos cp (qp (u.symm t))).ne' (Set.mem_univ t) (fJet (u.symm t)) fs.contDiffAt
  refine ⟨c,u,?_,?_,?_,fs,back,?_⟩
  · exact (le_div_iff₀ pos).mpr (by linarith)
  · change c*prim q 0=0
    rw [prim0,mul_zero]
  · change 4/prim q 1*prim q 1=4
    rw [div_mul_cancel₀ _ pos.ne']
  intro s hs
  have z : d s=b s := by
    rw [show d s=1+smoothTransition (2-s)*(b s-1) from rfl,
      smoothTransition.one_of_one_le (by linarith [hs.2])]
    ring
  change HasDerivAt f _ _
  simpa [q,z,div_eq_mul_inv] using fJet s

theorem Clock.pos (h : Clock b c u) : 0<c := by linarith [h.lower]

theorem Clock.cuts (h : Clock b c u) (t : ℝ) :
    u t ∈ Icc (0:ℝ) 4 ↔ t ∈ Icc (0:ℝ) 1 := by
  rw [mem_Icc,←h.init,←h.finish,u.le_iff_le,u.le_iff_le,h.init]
  rfl

theorem Clock.out (h : Clock b c u) {t : ℝ} (ht : t≤0 ∨ 4≤t) :
    u.symm t≤0 ∨ 1≤u.symm t := by
  rcases ht with l|l
  · left; rw [← u.le_iff_le,u.apply_symm_apply,h.init]; exact l
  right; rw [← u.le_iff_le,u.apply_symm_apply,h.finish]; exact l

end Beam
