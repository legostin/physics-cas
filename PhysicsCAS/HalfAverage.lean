module

public import PhysicsCAS.HalfMixed
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 2500000
@[expose] public section
noncomputable section
namespace CopyBound.Half
open Matrix Finset Nearest
open scoped ComplexConjugate ComplexOrder

/-! Average three related determinants, retaining the phase of the
cubic coefficient. No spectral decomposition is used. -/

def omega : ℂ := ⟨-1/2,Real.sqrt 3/2⟩

theorem omega_sq : omega^2=conj omega := by
  have h := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  apply Complex.ext <;> simp [omega,sq] <;> nlinarith

theorem omega_conj : omega*conj omega=1 := by
  have h := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  apply Complex.ext <;> simp [omega] <;> nlinarith

theorem omega_cube : omega^3=1 := by
  rw [pow_succ,omega_sq,mul_comm,omega_conj]

theorem norm_omega : ‖omega‖=1 := by
  have a := omega_conj
  rw [Complex.mul_conj',←Complex.ofReal_pow,Complex.ofReal_eq_one] at a
  nlinarith [norm_nonneg omega]

theorem omega_sum : 1+omega+conj omega=0 := by
  apply Complex.ext <;> norm_num [omega]

theorem triple (G X Y : Tensor) (a b : ℂ) :
    (G+(a•X+b•Y)).det=G.det+
     a*coeff G X+b*coeff G Y+a^2*coeff X G+b^2*coeff Y G+
     a*b*(mixedAdj X Y*G).trace+
     a^3*X.det+a^2*b*coeff X Y+a*b^2*coeff Y X+b^3*Y.det := by
  rw [det_plus,det_pair]
  simp only [coeff,adj_pair,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul]
  ring

theorem cycle_three (G X Y : Tensor) (a b : ℂ) :
    (G+(a•X+b•Y)).det+
    (G+((omega*a)•X+(conj omega*b)•Y)).det+
    (G+((conj omega*a)•X+(omega*b)•Y)).det=
      3*(G.det+a*b*(mixedAdj X Y*G).trace+a^3*X.det+b^3*Y.det) := by
  have hc : (conj omega)^2=omega := by rw [←map_pow,omega_sq,starRingEnd_self_apply]
  have hd : (conj omega)^3=1 := by rw [←map_pow,omega_cube,map_one]
  rw [triple,triple,triple]
  simp only [mul_pow,omega_sq,hc,omega_cube,hd]
  linear_combination
    (a*coeff G X+b*coeff G Y+a^2*coeff X G+b^2*coeff Y G+
      a^2*b*coeff X Y+a*b^2*coeff Y X)*omega_sum +
    (2*a*b*(mixedAdj X Y*G).trace)*omega_conj +
    (a^2*b*coeff X Y+a*b^2*coeff Y X)*omega_sq +
    (a^2*b*coeff X Y+a*b^2*coeff Y X)*hc

/-- The pure quadratic terms in the scalar shift cancel exactly. -/
theorem shifted_det (H : Tensor) (w : ℂ) :
    (H+w•(1:Tensor)).det-w*(H*(H+w•(1:Tensor))).trace =
      H.det+w^3+w*(H.trace^2-3*(H*H).trace)/2 := by
  have e := det_pair H 1 1 w
  rw [one_smul] at e
  rw [e]
  simp [coeff,adj_trace H,Matrix.mul_add]
  ring

end CopyBound.Half
