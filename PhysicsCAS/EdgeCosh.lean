module

public import PhysicsCAS.BeamBounds

/-! A uniform quadratic estimate on the exact displacement integrand. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse
namespace Edge

theorem sinhBound {x : ℝ} (l : 0≤x) (u : x≤1/2) : sinh x ≤ (13/12)*x := by
  let F (s : ℝ) := s+s^3/3-sinh s
  have j (s : ℝ) : HasDerivAt F (1+s^2-cosh s) s := by
    have i := hasDerivAt_id' s
    convert (i.add ((i.pow 3).div_const 3)).sub (hasDerivAt_sinh s) using 1
    ring
  have p : Differentiable ℝ F := fun s => (j s).differentiableAt
  have m : MonotoneOn F (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) p.continuous.continuousOn p.differentiableOn ?_
    intro s hs
    have r : s ∈ Icc 0 x := interior_subset hs
    have k : |s|≤1 := by rw [abs_of_nonneg r.1]; linarith [r.2]
    rw [(j s).deriv,cosh_eq]
    have a := (abs_le.mp (abs_exp_sub_one_sub_id_le k)).2
    have b := (abs_le.mp (abs_exp_sub_one_sub_id_le (x:=-s) (by rwa [abs_neg]))).2
    linarith
  have w := m (left_mem_Icc.mpr l) (right_mem_Icc.mpr l) l
  simp only [F,sinh_zero] at w
  have v := pow_le_pow_left₀ l u 2
  linarith [mul_le_mul_of_nonneg_right v l]

theorem sandwich {x : ℝ} (k : |x|≤1/2) :
    1+2*x^2≤cosh (2*x) ∧ cosh (2*x)≤1+(169/72)*x^2 := by
  have n := abs_nonneg x
  have v := pow_le_pow_left₀ n (self_le_sinh_iff.mpr n) 2
  have w := pow_le_pow_left₀ (sinh_nonneg_iff.mpr n) (sinhBound n k) 2
  have eq : sinh |x|^2=sinh x^2 := by
    rcases le_total 0 x with r|r
    · rw [abs_of_nonneg r]
    rw [abs_of_nonpos r,sinh_neg,neg_sq]
  rw [mul_pow] at w
  rw [eq,sq_abs] at v w
  rw [cosh_two_mul]
  constructor <;> linarith [cosh_sq_sub_sinh_sq x]

theorem compare {f : ℝ → ℝ} {e : ℝ} (h : Continuous f) (p : ∀ s, |f s|≤1/2)
    (he : 0<e) (hu : e≤1) :
    prim (mean f e) 1 ∈ Icc (1+2*e^2*prim (fun t => f t^2) 1)
      (1+(169/72)*e^2*prim (fun t => f t^2) 1) := by
  have r : Continuous (mean f e) := by unfold mean; fun_prop
  have z (t : ℝ) : |e*f t|≤1/2 := by
    rw [abs_mul,abs_of_pos he]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (p t)
  have c (a : ℝ) : Continuous (fun t => 1+a*e^2*f t^2) := by fun_prop
  have j (a : ℝ) : prim (fun t => 1+a*e^2*f t^2) 1=1+a*e^2*prim (fun t => f t^2) 1 := by
    have q : Continuous (fun t => a*e^2*f t^2) := by fun_prop
    unfold prim
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (q.intervalIntegrable _ _),intervalIntegral.integral_const_mul]
    simp
  rw [←j,←j]
  constructor
  · apply intervalIntegral.integral_mono_on zero_le_one ((c _).intervalIntegrable _ _)
      (r.intervalIntegrable _ _)
    intro t _
    dsimp only [mean]
    rw [mul_assoc (2:ℝ),mul_assoc (2:ℝ),← mul_pow]
    exact (sandwich (z t)).1
  apply intervalIntegral.integral_mono_on zero_le_one (r.intervalIntegrable _ _)
    ((c _).intervalIntegrable _ _)
  intro t _
  dsimp only [mean]
  rw [mul_assoc (2:ℝ),mul_assoc (169/72:ℝ),←mul_pow]
  exact (sandwich (z t)).2

end Edge
end Beam
