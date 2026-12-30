module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! Spectral expansion for independent copies of a finite positive list of modes. -/
@[expose] public section
noncomputable section
namespace MellinBox
open Real Finset MeasureTheory
set_option maxHeartbeats 1900000

def density (u r t : ℝ) := exp (u*t) * exp (-(r * exp t))

theorem gamma {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    (∫ t : ℝ, density u r t) = (1/r)^u * Gamma u := by
  rw [←integral_rpow_mul_exp_neg_mul_Ioi hu hr,←integral_comp_exp]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  dsimp only [density]
  rw [smul_eq_mul,←Real.exp_mul,←mul_assoc,←exp_add t (t*(u-1)),show t+t*(u-1) = u*t by ring]

theorem finite {u r : ℝ} (hu : 0 < u) (hr : 0 < r) : Integrable (density u r) := by
  by_contra h
  have e := (gamma hu hr).symm.trans (integral_undef h)
  exact (mul_pos (rpow_pos_of_pos (by positivity) _) (Gamma_pos_of_pos hu)).ne' e

variable {ι κ : Type*} [Fintype κ]

def theta (μ : κ → ℝ) (y : ℝ) := ∑ j, exp (-(μ j * exp y))

def level [Fintype ι] (μ : κ → ℝ) (b : ι → ℝ) (a : ι → κ) : ℝ :=
  ∑ i, μ (a i) * exp (b i)

omit [Fintype κ] in
theorem positive [Fintype ι] [Nonempty ι] (μ : κ → ℝ) (h : ∀ j, 0 < μ j)
    (b : ι → ℝ) (a : ι → κ) : 0 < level μ b a :=
  sum_pos (fun _ _ => mul_pos (h _) (exp_pos _)) univ_nonempty

theorem expand [DecidableEq ι] [Fintype ι] (μ : κ → ℝ) (u : ℝ) (b : ι → ℝ) (t : ℝ) :
    exp (u*t) * ∏ i, theta μ (t + b i) =
      ∑ a : ι → κ, density u (level μ b a) t := by
  unfold theta
  rw [Fintype.prod_sum (κ:=fun _ : ι => κ)
    (fun i j => exp (-(μ j * exp (t + b i)))),mul_sum]
  apply sum_congr rfl
  intro a _
  unfold density level
  rw [← exp_sum,sum_mul,←sum_neg_distrib]
  congr 2
  apply sum_congr rfl
  intro i _
  rw [exp_add]
  ring

theorem integrable [DecidableEq ι] [Fintype ι] [Nonempty ι] (μ : κ → ℝ)
    (h : ∀ j, 0 < μ j) (b : ι → ℝ) {u : ℝ} (hu : 0 < u) :
    Integrable (fun t : ℝ => exp (u*t) * ∏ i, theta μ (t + b i)) := by
  simp_rw [expand]
  exact integrable_finsetSum _ (f:=fun a => density u (level μ b a))
    (fun a _ => finite hu (positive μ h b a))

def series [DecidableEq ι] [Fintype ι] (μ : κ → ℝ) (u : ℝ) (b : ι → ℝ) : ℝ :=
  ∑ a : ι → κ, (1/level μ b a)^u

theorem transform [DecidableEq ι] [Fintype ι] [Nonempty ι] (μ : κ → ℝ)
    (h : ∀ j, 0 < μ j) (b : ι → ℝ) {u : ℝ} (hu : 0 < u) :
    (∫ t : ℝ, exp (u*t) * ∏ i, theta μ (t + b i)) = series μ u b * Gamma u := by
  simp_rw [expand]
  unfold series
  rw [integral_finsetSum _ (f:=fun a => density u (level μ b a))
    (fun a _ => finite hu (positive μ h b a)),sum_mul]
  exact sum_congr rfl fun a _ => gamma hu (positive μ h b a)

theorem constant (μ : κ → ℝ) (h : ∀ j, 0 < μ j) {u : ℝ} (hu : 0 < u)
    (k : ℕ) (hk : 0 < k) :
    Integrable (fun t => exp (u*t)*theta μ t ^ k) := by
  let : NeZero k := ⟨hk.ne'⟩
  simpa using integrable μ h (fun _ : Fin k => (0:ℝ)) hu

theorem mass (μ : κ → ℝ) (h : ∀ j, 0 < μ j) {u : ℝ} (hu : 0 < u)
    (k : ℕ) (hk : 0 < k) :
    (∫ t : ℝ, exp (u*t)*theta μ t ^ k) =
      series μ u (fun _ : Fin k => 0) * Gamma u := by
  let : NeZero k := ⟨hk.ne'⟩
  simpa using transform μ h (fun _ : Fin k => (0:ℝ)) hu

end MellinBox
