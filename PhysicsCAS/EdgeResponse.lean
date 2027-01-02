module

public import PhysicsCAS.EdgeSymmetry
public import PhysicsCAS.EdgeCosh

/-! Rigorous bounds on the electromagnetic displacement through the whole real tuning range. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse
namespace Edge

variable {n e a : ℝ} {g : ℝ → ℝ}

theorem cap {x : ℝ} (r : x ∈ Icc (0:ℝ) (3/64)) :
    1+2*x≤1/(1-x)^2 ∧ 1/(1-x)^2≤1+(8000/3721)*x := by
  have p : 0<1-x := by linarith [r.2]
  rw [le_div_iff₀ (pow_pos p 2),div_le_iff₀ (pow_pos p 2)]
  constructor
  · linarith only [mul_nonneg (sq_nonneg x) (show 0≤3-2*x by linarith [r.2])]
  have m := mul_nonneg (mul_nonneg r.1 (show 0≤3-64*x by linarith [r.2]))
    (show 0≤186-125*x by linarith [r.2])
  linarith only [m]

theorem bounds {v : ℝ} (hu : 0<e) (he : e≤1) (r : a ∈ Icc (0:ℝ) (1/16))
    (hv : v ∈ Icc (0:ℝ) (3/4)) : a*e^2*v ∈ Icc (0:ℝ) (3/64) := by
  refine ⟨mul_nonneg (mul_nonneg r.1 (sq_nonneg _)) hv.1,?_⟩
  calc
    a*e^2*v ≤ (1/16)*1^2*(3/4) := mul_le_mul
      (mul_le_mul r.2 (pow_le_pow_left₀ hu.le he 2) (sq_nonneg _) (by norm_num))
      hv.2 hv.1 (by norm_num)
    _ = 3/64 := by norm_num

theorem shadeRange (h : 2≤n) (x : ℝ) : shade n x ∈ Icc (0:ℝ) (3/4) := by
  rw [←trueMass,shade]
  rcases ends h x with u|u
  · rw [rampFull (show 3/4≤n*x by linarith),add_sub_cancel_left]
    exact rampRange _
  rw [rampFull (show 3/4≤n*(1-x) by linarith),add_sub_cancel_right]
  exact rampRange _

theorem encase (h : Continuous g) (m : ∀ x, g x ∈ Icc (0:ℝ) (3/4))
    (he : 0<e) (hu : e≤1) (r : a ∈ Icc (0:ℝ) (1/16)) :
    prim (lens g e a) 1 ∈ Icc (1+2*a*e^2*prim g 1) (1+(8000/3721)*a*e^2*prim g 1) := by
  have b (t : ℝ) := bounds he hu r (m t)
  have p (t : ℝ) : 0<cover g e a t := by unfold cover; linarith [(b t).2]
  have c : Continuous (lens g e a) :=
    continuous_const.div ((show Continuous (cover g e a) by unfold cover; fun_prop).pow 2)
      (fun t => pow_ne_zero 2 (p t).ne')
  have d (y : ℝ) : Continuous (fun t => 1+y*e^2*g t) := by fun_prop
  have j (y : ℝ) : prim (fun t => 1+y*e^2*g t) 1=1+y*e^2*prim g 1 := by
    have k : Continuous (fun t => y*e^2*g t) := by fun_prop
    unfold prim
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (k.intervalIntegrable _ _),intervalIntegral.integral_const_mul]
    simp
  rw [←j,←j]
  constructor
  · apply intervalIntegral.integral_mono_on zero_le_one ((d _).intervalIntegrable _ _)
      (c.intervalIntegrable _ _)
    intro t _
    dsimp only [lens,cover]
    exact le_trans (by apply le_of_eq; ring) (cap (b t)).1
  apply intervalIntegral.integral_mono_on zero_le_one (c.intervalIntegrable _ _)
    ((d _).intervalIntegrable _ _)
  intro t _
  dsimp only [lens,cover]
  linarith only [(cap (b t)).2]

theorem measured (h : 2≤n) (he : 0<e) (hu : e≤1) (r : a ∈ Icc (0:ℝ) (1/16)) :
    n*(prim (lens (shade n) e a) 1-1) ∈
      Icc ((3/2)*a*e^2*(n-1)) ((6000/3721)*a*e^2*(n-1)) := by
  obtain ⟨l,v⟩ := encase (shadeSmooth n).continuous (shadeRange h) he hu r
  have t := area h
  have k : 0≤n := by linarith
  constructor
  · linarith only [mul_le_mul_of_nonneg_left l k,congrArg (fun x : ℝ => a*e^2*x) t]
  linarith only [mul_le_mul_of_nonneg_left v k,congrArg (fun x : ℝ => a*e^2*x) t]

theorem displacement (h : 2≤n) (he : 0<e) (hu : e≤1) (r : a ∈ Icc (0:ℝ) (1/16)) :
    n*(prim (lens (shade n) e a) 1-1) ∈
      Icc ((3/2)*a*e^2*(n-1)) ((375/3721)*e^2*(n-1)) := by
  obtain ⟨l,v⟩ := measured h he hu r
  refine ⟨l,?_⟩
  linarith only [v,mul_le_mul_of_nonneg_right r.2 (mul_nonneg (sq_nonneg e)
    (show 0≤n-1 by linarith))]

end Edge
end Beam
