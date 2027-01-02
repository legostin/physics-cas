module

public import PhysicsCAS.GainExtremes
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 2800000
@[expose] public section
noncomputable section
namespace CopyBound.Gain
open Matrix Finset Nearest Half
open scoped ComplexConjugate

/-! Closed nearest-square error for any diagonal trace-free tensor.
This supplies exact training targets without using the proposed envelope. -/

variable {q : Fin 3 → ℂ} {i : Fin 3}

theorem diagonal_lower (h : (diagonal q).trace=0) (m : ∀ j, ‖q j‖^2 ≤ ‖q i‖^2)
    (R : Tensor) (f : Fits R) :
    power (diagonal q) - 3*‖q i‖^2/2 ≤ power (diagonal q-R) := by
  by_cases p : 0<‖q i‖^2
  · apply lower h p _ R f
    intro z
    unfold size
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [mulVec_diagonal,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (m j) (sq_nonneg _)
  have zero : q=0 := by
    funext j
    exact norm_eq_zero.mp (by nlinarith [m j])
  rw [zero]
  simpa [power] using nonneg (-R)

theorem diagonal_value (h : (diagonal q).trace=0) (i : Fin 3) :
    ∃ R, Fits R ∧ power (diagonal q-R) = power (diagonal q) - 3*‖q i‖^2/2 := by
  let v : Vector3 := Pi.single i 1
  let a := 3*q i/2
  have t : size v=1 := by simp [v,size,Pi.single_apply,apply_ite norm]
  have u : dot v=1 := by simp [v,dot,Pi.single_apply]
  have g : quad (diagonal q) (star v)=q i := by
    simp [quad,dotProduct,v,Pi.single_apply]
  refine ⟨copy a v,fits_copy _ _,?_⟩
  rw [Nearest.residual,power_copy,copy_pair h,g,t,u,norm_one]
  have k : conj (q i) * a=↑(3*‖q i‖^2/2 : ℝ) := by
    unfold a
    push_cast
    rw [←Complex.conj_mul']
    ring
  rw [k,Complex.ofReal_re]
  unfold a
  rw [norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_ofNat]
  ring

theorem diagonal_error (h : (diagonal q).trace=0) (m : ∀ j, ‖q j‖^2≤‖q i‖^2) :
    IsLeast (Errors (diagonal q)) (power (diagonal q) - 3*‖q i‖^2/2) := by
  refine ⟨diagonal_value h i,?_⟩
  rintro _ ⟨R,f,rfl⟩
  exact diagonal_lower h m R f


end CopyBound.Gain
