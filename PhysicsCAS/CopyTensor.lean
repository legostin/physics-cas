module

public import PhysicsCAS.CopySharp
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Test the trace-free symmetric square in the three-component representation.
The contraction here is complex bilinear. A Hermitian norm would lose the phase. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace CopyBound

open Matrix Finset
abbrev Vector3 := Fin 3 → ℂ
abbrev Tensor := Matrix (Fin 3) (Fin 3) ℂ

def dot (z : Vector3) := ∑ i, z i ^ 2
def line (z : Vector3) : Tensor := Matrix.of fun i j => z i * z j
def shift (a : ℂ) (z : Vector3) := a * dot z / 3
def copy (a : ℂ) (z : Vector3) : Tensor := a • line z - shift a z • (1 : Tensor)
def I₂ (Q : Tensor) := (Q*Q).trace
def I₃ (Q : Tensor) := (Q*Q*Q).trace

def energy {ι : Type} [Fintype ι] (u : ι → ℝ) := ∑ i, u i ^ 2
def mixed {ι : Type} [Fintype ι] (u v : ι → ℝ) := ∑ i, u i * v i

theorem gram {ι : Type} [Fintype ι] (u v : ι → ℝ) :
    Gram (energy u) (energy v) (mixed u v) :=
  ⟨sum_nonneg fun _ _ => sq_nonneg _,sum_nonneg fun _ _ => sq_nonneg _,
    sum_mul_sq_le_sq_mul_sq univ u v⟩

theorem split (z : Vector3) : dot z =
    field (energy (fun i => (z i).re)) (energy (fun i => (z i).im))
      (mixed (fun i => (z i).re) (fun i => (z i).im)) := by
  apply Complex.ext
  · simp only [dot,Complex.re_sum,field,energy,sq,Complex.mul_re,sum_sub_distrib]
  · simp only [dot,Complex.im_sum,field,mixed,sq,Complex.mul_im,mul_sum]
    apply sum_congr rfl
    intro i _
    ring

theorem line_trace (z : Vector3) : (line z).trace = dot z := by
  simp [line,trace,dot,sq]

theorem line_square (z : Vector3) : line z * line z = dot z • line z := by
  ext i j : 1
  simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,line,Matrix.of_apply,dot,sum_mul]
  apply sum_congr rfl
  intro k _
  ring

theorem zero_trace (a : ℂ) (z : Vector3) : (copy a z).trace=0 := by
  simp [copy,shift,line_trace]

theorem recurrence (a : ℂ) (z : Vector3) :
    copy a z * copy a z = shift a z • copy a z + (2 * shift a z ^ 2) • (1 : Tensor) := by
  simp only [copy,mul_sub,sub_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_one,Matrix.one_mul,line_square]
  ext i j : 1
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,shift]
  ring

theorem second (a : ℂ) (z : Vector3) : I₂ (copy a z) = 6 * shift a z ^ 2 := by
  simp [I₂,recurrence,zero_trace]
  ring

theorem third (a : ℂ) (z : Vector3) : I₃ (copy a z) = 6 * shift a z ^ 3 := by
  unfold I₃
  rw [recurrence,add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,
    trace_add,trace_smul,trace_smul,zero_trace]
  change shift a z • I₂ (copy a z) + _ = _
  rw [second]
  simp only [smul_eq_mul]
  ring

theorem square (a : ℂ) (z : Vector3) :
    I₂ (copy a z) = (2/3:ℂ) * a^2 * (dot z)^2 := by
  rw [second,shift]
  ring

theorem necessary (a : ℂ) (z : Vector3) :
    I₂ (copy a z)^3=6*I₃ (copy a z)^2 := by
  rw [second,third]
  ring

end CopyBound
