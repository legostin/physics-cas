module

public import PhysicsCAS.Pulses
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Twice integrate a smooth bump to make a step with controlled second derivative. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

def prim (f : ℝ → ℝ) (t : ℝ) := ∫ u in (0:ℝ)..t, f u

variable {f g : ℝ → ℝ}

theorem primJet (h : Continuous f) (s : ℝ) : HasDerivAt (prim f) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 s)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem evalPrim (h : Continuous g) (r : ∀ s, HasDerivAt f (g s) s) (t : ℝ) :
    prim g t=f t-f 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => r s) (h.intervalIntegrable _ _)

theorem primAdd (h : Continuous f) (a b : ℝ) :
    prim f b=prim f a+∫ t in a..b, f t :=
  (intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ _)
    (h.intervalIntegrable _ _)).symm

theorem primMono (h : Continuous f) (p : ∀ u, 0≤f u) : Monotone (prim f) := by
  intro s t hst
  rw [primAdd h s t]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hst fun u _ => p u)

theorem primSmooth (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (prim f) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (primJet h.continuous t).differentiableAt,?_⟩
  rwa [show deriv (prim f)=f from funext fun t => (primJet h.continuous t).deriv]

theorem prim0 (f : ℝ → ℝ) : prim f 0=0 := by simp [prim]

theorem early (p : ∀ t, t≤0 → f t=0) {t : ℝ} (ht : t≤0) : prim f t=0 := by
  unfold prim
  have u : ∫ s in (0:ℝ)..t, f s=∫ _ in (0:ℝ)..t, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_comm,uIcc_of_le ht]
    exact fun x hx => p _ hx.2
  rw [u]
  simp

theorem late (h : Continuous f) (p : ∀ t, 1≤t → f t=0)
    {t : ℝ} (ht : 1≤t) : prim f t=prim f 1 := by
  rw [primAdd h 1 t]
  have u : ∫ s in (1:ℝ)..t, f s=∫ _ in (1:ℝ)..t, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    exact fun x hx => p _ hx.1
  rw [u]
  simp

open Pulse

def mass := prim plateau 1
def ramp (t : ℝ) := prim (prim plateau) (4*t-1) - prim (prim plateau) (4*t-2)
def accel (t : ℝ) := 16*(plateau (4*t-1)-plateau (4*t-2))

theorem massRange : mass ∈ Icc (1/2:ℝ) 1 := by
  have h := smoothPulse.smooth.continuous
  have m := primMono h fun u => (plateauUnit u).1
  constructor
  · have j := m (by norm_num : (3/4:ℝ)≤1)
    rw [primAdd h (1/4) (3/4)] at j
    have u : (∫ x in (1/4:ℝ)..(3/4:ℝ), plateau x)=1/2 := by
      calc
        _ = ∫ _ in (1/4:ℝ)..(3/4:ℝ), (1:ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le (by norm_num : (1/4:ℝ)≤3/4)]
          exact fun t ht => smoothPulse.top t ht
        _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; norm_num
    have l := m (by norm_num : (0:ℝ)≤1/4)
    rw [prim0] at l
    unfold mass
    linarith
  · have u := intervalIntegral.integral_mono_on (μ:=volume) (f:=plateau) (g:=fun _ => (1:ℝ))
      zero_le_one (h.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (fun x _ => (plateauUnit x).2)
    simpa [mass,prim] using u

theorem rampZero {t : ℝ} (ht : t≤1/4) : ramp t=0 := by
  have h : ∀ t, t≤0 → prim plateau t=0 :=
    fun _ l => early (fun s a => smoothPulse.loc s (.inl a)) l
  rw [ramp,early h (by linarith : 4*t-1≤0),early h (by linarith : 4*t-2≤0),sub_zero]

theorem rampFull {t : ℝ} (ht : 3/4≤t) : ramp t=mass := by
  have h := smoothPulse.smooth
  rw [ramp,primAdd (primSmooth h).continuous (4*t-2) (4*t-1),add_sub_cancel_left]
  calc
    _ = ∫ _ in (4*t-2)..(4*t-1), mass := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by linarith : 4*t-2≤4*t-1)]
      intro x hx
      exact late h.continuous (fun s a => smoothPulse.loc s (.inr a)) (by linarith [hx.1])
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring

theorem rampSmooth : ContDiff ℝ ∞ ramp := by
  have h := primSmooth (primSmooth smoothPulse.smooth)
  unfold ramp
  fun_prop

theorem rampJet (t : ℝ) : HasDerivAt ramp
    (4*(prim plateau (4*t-1)-prim plateau (4*t-2))) t := by
  have h := (primSmooth smoothPulse.smooth).continuous
  have i := (hasDerivAt_id' t).const_mul 4
  convert ((primJet h _).scomp t (i.sub_const 1)).sub
    ((primJet h _).scomp t (i.sub_const 2)) using 1
  · rfl
  simp only [smul_eq_mul]
  ring

theorem accelJet (t : ℝ) : HasDerivAt (deriv ramp) (accel t) t := by
  rw [show deriv ramp=(fun s => 4*(prim plateau (4*s-1)-prim plateau (4*s-2))) from
    funext fun s => (rampJet s).deriv]
  have h := smoothPulse.smooth.continuous
  have i := (hasDerivAt_id' t).const_mul 4
  convert (((primJet h _).comp t (i.sub_const 1)).sub
    ((primJet h _).comp t (i.sub_const 2))).const_mul 4 using 1
  · rfl
  unfold accel
  ring

theorem rampRange (t : ℝ) : ramp t ∈ Icc 0 mass := by
  have h := primMono smoothPulse.smooth.continuous fun s => (plateauUnit s).1
  have m : Monotone ramp := by
    apply monotone_of_deriv_nonneg (rampSmooth.differentiable (by simp))
    intro x
    rw [(rampJet x).deriv]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (h (by linarith : 4*x-2≤4*x-1)))
  have a := m (min_le_right (1/4:ℝ) t)
  have b := m (le_max_left t (3/4:ℝ))
  rw [rampZero (min_le_left _ _)] at a
  rw [rampFull (le_max_right _ _)] at b
  exact ⟨a,b⟩

end Beam
