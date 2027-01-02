module

public import PhysicsCAS.HalfAverage
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 2500000
@[expose] public section
noncomputable section
namespace CopyBound.Half
open Matrix Finset Nearest
open scoped ComplexConjugate ComplexOrder

/-! The slack of the three-point test is a sum of two squares when
the phase is a cube root of the determinant. -/

def central (Q : Tensor) : Tensor :=
  (power Q:ℂ) • (1:Tensor) - (Q*Qᴴ+Qᴴ*Q)

def centered (Q : Tensor) : Tensor :=
  central Q - ((power Q:ℂ)/3) • (1:Tensor)

def spread (Q : Tensor) : ℝ := power (centered Q)

def trial (Q : Tensor) (c : ℂ) :=
  central Q + ((‖c‖:ℂ)^2 • (1:Tensor)) + ((-conj c) • Q + (-c) • Qᴴ)

theorem pow_trace (Q : Tensor) : (power Q:ℂ)=(Q*Qᴴ).trace := by
  rw [power_self]
  simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,pairing]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem central_trace (Q : Tensor) : (central Q).trace = power Q := by
  rw [central,trace_sub,trace_add,trace_mul_comm Qᴴ,trace_smul,trace_one,←pow_trace]
  simp [Fintype.card_fin]
  ring

theorem central_star (Q : Tensor) : (central Q)ᴴ = central Q := by
  simp [central]

theorem centered_star (Q : Tensor) : (centered Q)ᴴ = centered Q := by
  simp [centered,central_star]

theorem spread_trace (Q : Tensor) :
    (spread Q:ℂ)=(central Q * central Q).trace - (power Q:ℂ)^2/3 := by
  rw [spread,pow_trace,centered_star]
  simp [centered,Matrix.sub_mul,Matrix.mul_sub,central_trace]
  ring

theorem mixed_star (Q : Tensor) : coeff Qᴴ Q=conj (coeff Q Qᴴ) := by
  rw [coeff,coeff,←adjugate_conjTranspose]
  change _ = star _
  rw [←trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,trace_mul_comm]

theorem central_mixed {Q : Tensor} (tr : Q.trace=0) :
    mixedAdj Q Qᴴ= -central Q := by
  rw [mixed_traceless tr (by simp [tr]),central,neg_sub,pow_trace]

theorem central_det {Q : Tensor} (tr : Q.trace=0) :
    (central Q).det=(‖Q.det‖:ℂ)^2-(‖coeff Q Qᴴ‖:ℂ)^2 := by
  have e := mixed_det Q Qᴴ
  rw [central_mixed tr,det_neg,Fintype.card_fin,mixed_star,det_conjTranspose] at e
  change (-1:ℂ)^3*(central Q).det = coeff Q Qᴴ * conj (coeff Q Qᴴ) - Q.det*conj Q.det at e
  rw [Complex.mul_conj',Complex.mul_conj'] at e
  linear_combination -e

theorem trial_star (Q : Tensor) (c : ℂ) : (trial Q c)ᴴ=trial Q c := by
  simp [trial,central_star,add_comm]

theorem power_zero {Q : Tensor} (e : power Q=0) : Q=0 := by
  ext i j : 1
  have a (i : Fin 3) : (0:ℝ)≤∑ j, ‖Q i j‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have b := (sum_eq_zero_iff_of_nonneg fun i _ => a i).mp e i (mem_univ i)
  have f := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖Q i k‖).mp b j (mem_univ j)
  simpa using f

end CopyBound.Half
