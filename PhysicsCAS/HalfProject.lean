module

public import PhysicsCAS.HalfVector
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 2500000
@[expose] public section
noncomputable section
namespace CopyBound.Half
open Matrix Finset Nearest
open scoped ComplexConjugate ComplexOrder

/-! Project along an arbitrary complex direction at any shift. This is also
the lower-bound direction of a two-real-variable distance calculation. -/

def shifted (Q : Tensor) (b : ℂ) := Q+b•(1:Tensor)

theorem shift_size {Q : Tensor} (t : Q.trace=0) (b : ℂ) :
    power (shifted Q b)=power Q+3*‖b‖^2 := by
  apply Complex.ofReal_injective
  push_cast
  rw [pow_trace,pow_trace]
  simp [shifted,Matrix.add_mul,Matrix.mul_add,t,←Complex.conj_mul']
  ring

theorem drop_trace {Q : Tensor} (t : Q.trace=0) (a b : ℂ) (z : Vector3) :
    power (Q-copy a z)≤power (shifted Q b-a•line z) := by
  have e : (Q-copy a z).trace=0 := by rw [trace_sub,zero_trace,t,sub_zero]
  have q := shift_size e (b-shift a z)
  have k : shifted (Q-copy a z) (b-shift a z)=shifted Q b-a•line z := by
    rw [shifted,copy,shifted,sub_smul]
    abel
  rw [k] at q
  rw [q]
  exact le_add_of_nonneg_right (by positivity)

theorem line_cost (z : Vector3) (a : ℂ) :
    power (a•line (star z))=‖a‖^2*size z^2 := by
  simp [power,line,Fin.sum_univ_succ,mul_pow,size]
  ring

theorem line_pair (A : Tensor) (z : Vector3) (a : ℂ) :
    pairing A (a•line (star z))=conj (quad A z) * a := by
  simp [pairing,quad,line,mulVec,dotProduct,Fin.sum_univ_succ]
  ring

theorem coeff_gain (q : ℂ) {r : ℝ} (hr : 0<r) :
    ‖q / (↑r : ℂ)^2‖^2 * r^2 - 2*(conj q * (q / (↑r : ℂ)^2)).re = -(‖q‖^2/r^2) := by
  rw [←mul_div_assoc,Complex.conj_mul',←Complex.ofReal_pow,←Complex.ofReal_pow,
      ←Complex.ofReal_div,Complex.ofReal_re,norm_div]
  simp only [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  field_simp
  ring

theorem line_project (A : Tensor) {z : Vector3} (nz : z≠0) :
    ∃ a : ℂ, power (A-a•line (star z)) = power A-‖quad A z‖^2/size z^2 := by
  refine ⟨quad A z/(↑(size z):ℂ)^2,?_⟩
  rw [Nearest.residual,line_cost,line_pair]
  linarith only [coeff_gain (quad A z) (sz_pos nz)]

theorem improve {Q : Tensor} (t : Q.trace=0) (b : ℂ) {x : Vector3} (hx : x≠0)
    (s : (shifted Q b).IsSymm) :
    ∃ R : Tensor, Fits R ∧ power (Q-R) ≤
          power Q + 3*‖b‖^2 - size (shifted Q b *ᵥ x)/size x := by
  by_cases e : shifted Q b *ᵥ x=0
  · refine ⟨0,?_,?_⟩
    · rw [show (0:Tensor) = copy 0 0 by simp [copy,shift]]
      exact fits_copy _ _
    · simp [e,size]
  obtain ⟨z,nz,d⟩ := direction s hx e
  obtain ⟨a,h⟩ := line_project (shifted Q b) nz
  refine ⟨copy a (star z),fits_copy _ _,(drop_trace t a b (star z)).trans ?_⟩
  rw [h,shift_size t]
  exact sub_le_sub_left ((div_le_div_iff₀ (sz_pos hx) (pow_pos (sz_pos nz) 2)).mpr d) _

end CopyBound.Half
