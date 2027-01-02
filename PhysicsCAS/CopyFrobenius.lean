module

public import PhysicsCAS.CopyWave
public import PhysicsCAS.CopyEnvelope

/-! Hermitian measurement norm on complex symmetric trace-free tensors.
Only the square construction itself uses a bilinear contraction. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
@[expose] public section
noncomputable section
namespace CopyBound.Nearest
open Wave Matrix Finset
open scoped ComplexConjugate
open Complex (I)

def power (Q : Tensor) : ℝ := ∑ i, ∑ j, ‖Q i j‖^2
def pairing (Q R : Tensor) : ℂ := ∑ i, ∑ j, conj (Q i j) * R i j
def size (z : Vector3) : ℝ := ∑ i, ‖z i‖^2
def left (z : Vector3) := z 1 - I * z 2
def right (z : Vector3) := z 1 + I * z 2

theorem nonneg (Q : Tensor) : 0≤power Q :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem residual (Q R : Tensor) :
    power (Q-R) = power Q + power R - 2*(pairing Q R).re := by
  simp only [power,pairing,Complex.re_sum,←sum_add_distrib,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [Matrix.sub_apply,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem power_self (Q : Tensor) : ↑(power Q) = pairing Q Q := by
  simp [power,pairing,Complex.conj_mul']

theorem power_family (d n : ℂ) : power (family d n) = 6*‖d‖^2 + 4*‖n‖^2 := by
  apply Complex.ofReal_inj.mp
  rw [power_self]
  simp [pairing,family,base,wave,Fin.sum_univ_succ,←Complex.conj_mul']
  ring_nf
  simp [Complex.I_sq,map_ofNat]
  ring

theorem power_copy (a : ℂ) (z : Vector3) :
    power (copy a z) = ‖a‖^2 * (size z^2 - ‖dot z‖^2/3) := by
  apply Complex.ofReal_inj.mp
  rw [power_self]
  simp [pairing,copy,line,shift,size,Fin.sum_univ_succ,←Complex.conj_mul']
  simp [dot,Fin.sum_univ_succ]
  ring

theorem pairing_copy (d n a : ℂ) (z : Vector3) :
    pairing (family d n) (copy a z) =
      a*(conj d*(2*z 0^2-left z*right z)+conj n*left z^2) := by
  simp [pairing,copy,line,family,base,wave,Fin.sum_univ_succ,left,right]
  ring_nf
  simp [Complex.I_sq,map_ofNat]
  ring

theorem dot_eq (z : Vector3) : dot z = z 0^2 + left z*right z := by
  simp [dot,Fin.sum_univ_succ,left,right]
  ring_nf
  simp [Complex.I_sq]

theorem size_eq (z : Vector3) :
    size z = ‖z 0‖^2 + (‖left z‖^2+‖right z‖^2)/2 := by
  simp [size,Fin.sum_univ_succ,left,right,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem power_lower (a : ℂ) (z : Vector3) :
    ‖a‖^2 * lower (‖z 0‖^2) ‖left z‖ ‖right z‖ ≤ power (copy a z) := by
  rw [power_copy,size_eq]
  have p : ‖dot z‖ ≤ ‖z 0‖^2 + ‖left z‖*‖right z‖ := by
    rw [dot_eq]
    apply (norm_add_le _ _).trans_eq
    rw [norm_pow,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) p _) (by norm_num)) _) (sq_nonneg _)

theorem pairing_upper (d n a : ℂ) (z : Vector3) :
    (pairing (family d n) (copy a z)).re ≤
      ‖a‖*(‖d‖*(2*‖z 0‖^2+‖left z‖*‖right z‖)+‖n‖*‖left z‖^2) := by
  rw [pairing_copy]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj,norm_pow]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans_eq
  rw [norm_mul,norm_pow,norm_mul,Complex.norm_ofNat]

/-- Uniform over every complex factor and every vector, including null factors. -/
theorem bound (d n : ℂ) {r : ℝ} (hd : 0<‖d‖) (hr : 0<r)
    (h : tilt ‖d‖ ‖n‖ r=0) (a : ℂ) (z : Vector3) :
    errorSq ‖d‖ ‖n‖ r ≤ power (family d n - copy a z) := by
  rw [residual,power_family,errorSq]
  have g : 0<best ‖d‖ ‖n‖ r := lt_max_of_lt_left (by positivity)
  have k := combined hd (norm_nonneg _) hr h _ ‖left z‖ ‖right z‖ (sq_nonneg ‖z 0‖)
  have gain := savings (A:=‖a‖) g k
  linarith only [gain,pairing_upper d n a z,power_lower a z]

end CopyBound.Nearest
