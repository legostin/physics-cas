module

public import PhysicsCAS.BeamResult

/-! Estimate the focusing of parallel rays directly from a bound on the optical profile. The transfer retains a strictly negative velocity kick. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

variable {w b v : ℝ → ℝ} {c : ℝ} {u : ℝ ≃o ℝ}

theorem shortIntegral {q : ℝ → ℝ} {A t : ℝ} (r : Continuous q) (p : 0≤A)
    (ht : t ∈ Icc 0 1) (bound : ∀ s ∈ Icc 0 t, q s≤A) : prim q t≤A := by
  have m := intervalIntegral.integral_mono_on (μ:=volume) (g:=fun _ => A)
    ht.1 (r.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) bound
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at m
  exact m.trans (mul_le_of_le_one_left p ht.2)

namespace Gauge
variable (h : Gauge w b v c u)
include h

theorem increases (p : ∀ s, 0≤w s) : Monotone v ∧ MonotoneOn b (Ici 0) := by
  have a : Monotone v := by
    apply monotone_of_deriv_nonneg (fun t => (h.base.vel t).differentiableAt)
    intro t
    rw [(h.base.vel t).deriv]
    exact mul_nonneg (p t) (h.pos t).le
  refine ⟨a,monotoneOn_of_deriv_nonneg (convex_Ici _)
    h.smooth.continuous.continuousOn (diff h.smooth).differentiableOn ?_⟩
  intro s hs
  rw [(h.base.pos s).deriv,←h.base.rest]
  exact a (show 0≤s from interior_subset hs)

theorem area (r : Continuous w) (t : ℝ) : prim (fun s => w s*b s) t=v t ∧
    prim v t=b t-1 := by
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun s => (h.base.vel s).continuousAt
  rw [evalPrim (g:=fun s => w s*b s) (r.mul h.smooth.continuous) h.base.vel,
      evalPrim cv h.base.pos,h.base.rest,h.base.init,sub_zero]
  exact ⟨rfl,rfl⟩

theorem limit (r : Continuous w) (p : ∀ s, 0≤w s) {A : ℝ} (ha : 0≤A)
    (l : ∀ s ∈ Icc (0:ℝ) 1, w s≤A) {t : ℝ} (ht : t ∈ Icc 0 1) :
    b t-1≤v t ∧ v t≤A*b t := by
  obtain ⟨j,k⟩ := h.increases p
  obtain ⟨f,g⟩ := h.area r t
  have a : 0≤v t := h.base.rest.ge.trans (j ht.1)
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun s => (h.base.vel s).continuousAt
  constructor
  · rw [← g]
    exact shortIntegral cv a ht (fun s hs => j hs.2)
  rw [← f]
  exact shortIntegral (r.mul h.smooth.continuous) (mul_nonneg ha (h.pos t).le) ht
    (fun s hs => mul_le_mul (l s ⟨hs.1,hs.2.trans ht.2⟩)
      (k hs.1 ht.1 hs.2) (h.pos s).le ha)

theorem bound (r : Continuous w) (p : ∀ s, 0≤w s) (l : ∀ s ∈ Icc (0:ℝ) 1, w s≤1/2)
    {t : ℝ} (ht : t ∈ Icc 0 1) : b t≤2 := by
  obtain ⟨a,k⟩ := h.limit r p (by norm_num : (0:ℝ)≤1/2) l ht
  linarith

theorem kick (r : Continuous w) (p : ∀ s, 0≤w s)
    (hit : ∃ t ∈ Icc (0:ℝ) 1, 0<w t) (m : ℝ) :
    (matrix (b 1) (v 1) c m).c<0 := by
  have j : 0<v 1 := by
    rw [←(h.area r 1).1]
    obtain ⟨t,k,l⟩ := hit
    exact intervalIntegral.integral_pos zero_lt_one
      (r.mul h.smooth.continuous).continuousOn
      (fun s _ => mul_nonneg (p s) (h.pos s).le) ⟨t,k,mul_pos l (h.pos t)⟩
  exact div_neg_of_neg_of_pos (neg_neg_of_pos j) h.time.pos

theorem attenuation (r : Continuous w) (p : ∀ s, 0≤w s)
    (l : ∀ s ∈ Icc (0:ℝ) 1, w s≤1/2) {t : ℝ} (ht : t ∈ Icc 0 1) :
    b t^2/c ∈ Ioc (0:ℝ) 1 := by
  have j := h.pos t
  exact ⟨div_pos (sq_pos_of_pos j) h.time.pos,(div_le_one h.time.pos).mpr
    (by nlinarith [h.bound r p l ht,h.time.lower])⟩

end Gauge

variable {n e : ℝ} {f g : ℝ → ℝ}

theorem Gate.hit (h : Gate n f g) (he : 0<e) :
    ∃ t ∈ Icc (0:ℝ) 1, 0<weight f e t := by
  have hn : 0<n := by linarith [h.wide]
  refine ⟨1/2/n,⟨by positivity,(div_le_iff₀ hn).mpr (by linarith [h.wide])⟩,?_⟩
  rw [weight,h.peak]
  positivity

end Beam
