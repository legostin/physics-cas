module

public import PhysicsCAS.GainFrame
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 2800000
@[expose] public section
noncomputable section
namespace CopyBound.Gain
open Matrix Finset Nearest Half
open scoped ComplexConjugate

/-! The gain test only uses unitary invariants and a unit vector.
Scalar homogeneity also allows an arbitrary global phase. -/

def phase (Q : Tensor) := ‖I₂ Q‖=(I₂ Q).re

variable {Q U : Tensor} {d : ℂ}

theorem smul_power (d : ℂ) (Q : Tensor) : power (d•Q)=‖d‖^2 * power Q := by
  simp [power,mul_pow,mul_sum]

theorem smul_second (d : ℂ) (Q : Tensor) : I₂ (d•Q)=d^2*I₂ Q := by
  rw [I₂,I₂,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,smul_eq_mul,
      smul_eq_mul,sq,mul_assoc]

theorem smul_inner (d : ℂ) (Q : Tensor) (x : Vector3) :
    inner (d•Q) x=d*inner Q x := by
  rw [inner,inner,smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem unscale (n : d≠0) (g : Good (d•Q)) : Good Q := by
  obtain ⟨x,p,h⟩ := g
  refine ⟨x,p,?_⟩
  rw [smul_power,smul_second,norm_mul,norm_pow,smul_mulVec,sz_smul,smul_inner,norm_mul,mul_pow] at h
  apply le_of_mul_le_mul_left _ (pow_pos (norm_pos_iff.mpr n) 2)
  linarith only [h]

theorem orient (Q : Tensor) : ∃ d : ℂ, d≠0 ∧ phase (d•Q) := by
  by_cases t : I₂ Q=0
  · exact ⟨1,one_ne_zero,by simp [phase,t]⟩
  obtain ⟨d,h⟩ : ∃ d : ℂ, d^2=(I₂ Q)⁻¹ :=
    ⟨_,Complex.cpow_nat_inv_pow _ (by decide : 2≠0)⟩
  have u : I₂ (d•Q)=1 := by rw [smul_second,h,inv_mul_cancel₀ t]
  refine ⟨d,?_,by simp [phase,u]⟩
  intro e
  rw [e,smul_second] at u
  norm_num at u

theorem phase_im (t : phase Q) : (I₂ Q).im=0 := by
  have h := Complex.sq_norm (I₂ Q)
  rw [t,Complex.normSq_apply] at h
  nlinarith

theorem phase_scale (t : phase Q) (u : ℝ) : phase ((u:ℂ)•Q) := by
  rw [phase,smul_second,norm_mul,norm_pow,t,←Complex.ofReal_pow,Complex.mul_re,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

def turn (U Q : Tensor) := Uᴴ*Q*U

theorem turn_trace (e : U*Uᴴ=1) (Q : Tensor) : (turn U Q).trace=Q.trace := by
  rw [turn,trace_mul_comm (Uᴴ*Q),← Matrix.mul_assoc,e,one_mul]

theorem turn_mul (e : U*Uᴴ=1) (Q R : Tensor) : turn U Q * turn U R=turn U (Q*R) := by
  unfold turn
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc U Uᴴ,e,one_mul]

theorem turn_power (e : U*Uᴴ=1) (Q : Tensor) : power (turn U Q)=power Q := by
  have a : (turn U Q)ᴴ=turn U Qᴴ := by simp [turn,Matrix.mul_assoc]
  apply Complex.ofReal_injective
  rw [pow_trace,pow_trace,a,turn_mul e,turn_trace e]

theorem turn_second (e : U*Uᴴ=1) (Q : Tensor) : I₂ (turn U Q)=I₂ Q := by
  rw [I₂,I₂,turn_mul e,turn_trace e]

theorem rotate_inner (U Q : Tensor) (x : Vector3) :
    inner Q (U *ᵥ x)=inner (turn U Q) x := by
  rw [inner,inner,turn,star_mulVec,←dotProduct_mulVec,←mulVec_mulVec,
    ←mulVec_mulVec]

theorem rotate_size (e : Uᴴ*U=1) (x : Vector3) : size (U *ᵥ x)=size x := by
  apply Complex.ofReal_injective
  rw [←sz_mul,e,one_mulVec,sz_dot]

theorem unturn (e : U*Uᴴ=1) (f : Uᴴ*U=1) (g : Good (turn U Q)) : Good Q := by
  obtain ⟨x,p,h⟩ := g
  refine ⟨U *ᵥ x,(rotate_size f _).trans p,?_⟩
  have k : U *ᵥ (turn U Q *ᵥ x)=Q *ᵥ (U *ᵥ x) := by
    simp only [turn,mulVec_mulVec,←Matrix.mul_assoc,e,one_mul]
  rw [rotate_inner,←k,rotate_size f,←turn_power e Q,←turn_second e Q]
  exact h


end CopyBound.Gain
