module

public import PhysicsCAS.CopyWave
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Explicit complex orthogonal changes of frame. The null amplitude may be
arbitrarily small in an admissible frame while a second factor remains necessary. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace CopyBound.Wave
open Matrix
open Complex (I)

def change (c s : ℂ) : Tensor := !![1,0,0;0,c,-I*s;0,I*s,c]

theorem orthogonal {c s : ℂ} (h : c^2-s^2=1) :
    (change c s)ᵀ * change c s = 1 ∧ (change c s).det=1 := by
  have sub : c^2 = 1+s^2 := by linear_combination h
  constructor
  · ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [change,Matrix.mul_apply,Fin.sum_univ_succ] <;>
      ring_nf <;> simp [Complex.I_sq,sub]
  rw [change,Matrix.det_fin_three]
  simp
  ring_nf
  simp [Complex.I_sq,sub]

theorem transform {c s : ℂ} (h : c^2-s^2=1) (d n : ℂ) :
    change c s * family d n * (change c s)ᵀ = family d ((c+s)^2*n) := by
  have sub : c^2 = 1+s^2 := by linear_combination h
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [change,Matrix.mul_apply,Fin.sum_univ_succ,family,base,wave] <;>
    ring_nf <;> simp [Complex.I_sq,sub] <;> ring

theorem boost (b : ℝ) (hb : 0<b) (d n : ℂ) :
    ∃ M : Tensor, Mᵀ*M=1 ∧ M.det=1 ∧
      M * family d n * Mᵀ = family d ((b:ℂ)^2*n) := by
  let c : ℂ := (b+(b:ℂ)⁻¹)/2
  let s : ℂ := (b-(b:ℂ)⁻¹)/2
  have nz : (b:ℂ)≠0 := by exact_mod_cast hb.ne'
  have h : c^2-s^2=1 := by unfold c s; field_simp; ring
  have eq : c+s=(b:ℂ) := by unfold c s; ring
  exact ⟨_,(orthogonal h).1,(orthogonal h).2,by rw [transform h,eq]⟩

end CopyBound.Wave
