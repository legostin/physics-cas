module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.LinearCombination

/-! An optical period can be traversed an arbitrary positive integral
number of times. The total response of any continuous function of
the profile stays fixed, including both ray kernels. -/
@[expose] public section
noncomputable section
namespace Rosen
open Real MeasureTheory Function
set_option maxHeartbeats 1800000

def repeatAt (w : ℝ → ℝ) (n : ℕ) (s : ℝ) := w (n*s)

theorem cycles {w : ℝ → ℝ} {T : ℝ} (hc : Continuous w) (hp : Periodic w T)
    {n : ℕ} (hn : 0<n) : (∫ s in (0:ℝ)..T, repeatAt w n s) = ∫ s in (0:ℝ)..T, w s := by
  apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by positivity)
  unfold repeatAt
  rw [intervalIntegral.mul_integral_comp_mul_left,mul_zero]
  have h := hp.intervalIntegral_add_zsmul_eq n 0 (fun a b => hc.intervalIntegrable _ _)
  simpa [zsmul_eq_mul,nsmul_eq_mul] using h

theorem response {w : ℝ → ℝ} {T : ℝ} (hc : Continuous w) (hp : Periodic w T)
    {n : ℕ} (hn : 0<n) {F : ℝ → ℝ} (hf : Continuous F) :
    (∫ s in (0:ℝ)..T, F (repeatAt w n s)) = ∫ s in (0:ℝ)..T, F (w s) :=
  cycles (hf.comp hc) (fun s => congrArg F (hp s)) hn

/-- Differentiated observables need not be invariant. -/
theorem gradient {w : ℝ → ℝ} {T : ℝ} (hc : Continuous w) (hp : Periodic w T)
    {n : ℕ} (hn : 0<n) :
    (∫ s in (0:ℝ)..T, (n*repeatAt w n s)^2) = (n:ℝ)^2*(∫ s in (0:ℝ)..T, w s ^ 2) := by
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul]
  exact congrArg ((n:ℝ)^2 * ·) (response hc hp hn (F:=fun x => x^2) (by fun_prop))

def phase (p : ℝ → ℝ) (s : ℝ) := p (sin s ^ 2)
def speed (d : ℝ → ℝ) (s : ℝ) := 2*sin s*cos s*d (sin s ^ 2)
def strain (d : ℝ → ℝ) (x : ℝ) := 4*x*(1-x)*d x^2

theorem repeated (p : ℝ → ℝ) : Periodic (phase p) π := by
  intro s
  simp [phase,sin_add_pi]

theorem repeatedSpeed (d : ℝ → ℝ) : Periodic (speed d) π := by
  intro s
  simp [speed,sin_add_pi,cos_add_pi]

theorem squareSpeed (d : ℝ → ℝ) (s : ℝ) :
    speed d s ^ 2 = strain d (sin s ^ 2) := by
  unfold speed strain
  linear_combination 4 * sin s ^ 2 * d (sin s ^ 2) ^ 2 * sin_sq_add_cos_sq s

theorem hasSpeed {p d : ℝ → ℝ} (hd : ∀ x, HasDerivAt p (d x) x) (s : ℝ) :
    HasDerivAt (phase p) (speed d s) s := by
  convert (hd _).comp s ((hasDerivAt_sin s).fun_pow 2) using 1
  · rfl
  unfold speed
  ring

theorem repeatSpeed {p d : ℝ → ℝ} (hd : ∀ x, HasDerivAt p (d x) x) (n : ℕ) (s : ℝ) :
    HasDerivAt (repeatAt (phase p) n) (n*repeatAt (speed d) n s) s := by
  have h := hasSpeed hd ((n:ℝ)*s)
  convert h.comp s ((hasDerivAt_id' s).const_mul ↑n) using 1
  · rfl
  unfold repeatAt
  ring

end Rosen
