import PhysicsCAS.Copies
import Mathlib.Tactic.FinCases

noncomputable section
namespace Generated
open CopyBound CopyBound.Nearest CopyBound.Wave
open scoped Matrix
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000

def datum : Tensor :=
  !![(⟨-7, -7/2⟩ : ℂ), (⟨-3, 6⟩ : ℂ), (⟨24, 12⟩ : ℂ);
     (⟨-3, 6⟩ : ℂ), (⟨-22, -11⟩ : ℂ), (⟨-6, 12⟩ : ℂ);
     (⟨24, 12⟩ : ℂ), (⟨-6, 12⟩ : ℂ), (⟨29, 29/2⟩ : ℂ)]

private def product : Tensor :=
  !![(⟨1767/4, 589⟩ : ℂ), (⟨-114, 171/2⟩ : ℂ), (⟨342, 456⟩ : ℂ);
     (⟨-114, 171/2⟩ : ℂ), (⟨228, 304⟩ : ℂ), (⟨-228, 171⟩ : ℂ);
     (⟨342, 456⟩ : ℂ), (⟨-228, 171⟩ : ℂ), (⟨3819/4, 1273⟩ : ℂ)]

private theorem multiplication : datum*datum=product := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [Complex.ext_iff,datum,product,Matrix.mul_apply,Fin.sum_univ_succ]

private theorem i2 : I₂ datum=(⟨3249/2, 2166⟩ : ℂ) := by
  rw [I₂,multiplication]
  norm_num [product,Matrix.trace,Fin.sum_univ_succ,Complex.ext_iff]

private theorem i3 : I₃ datum=(⟨20577/2, 226347/4⟩ : ℂ) := by
  rw [I₃,multiplication]
  norm_num [product,datum,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ,Complex.ext_iff]

private theorem scalar : I₂ datum^3=6*I₃ datum^2 := by
  rw [i2,i3]
  norm_num [Complex.ext_iff,pow_succ]

def vector : Vector3 := ![(⟨12, 6⟩ : ℂ), (⟨-3, 6⟩ : ℂ), (⟨24, 12⟩ : ℂ)]
def factor : ℂ := (⟨1/15, -1/30⟩ : ℂ)

private theorem rebuilt : datum=copy factor vector := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [datum,copy,factor,vector,line,shift,dot,Fin.sum_univ_succ,
      Complex.ext_iff,Complex.div_re,Complex.div_im,Complex.normSq_apply,sq]

theorem constraints : I₂ datum=(⟨3249/2, 2166⟩ : ℂ) ∧ I₃ datum=(⟨20577/2, 226347/4⟩ : ℂ) ∧ (I₂ datum^3=6*I₃ datum^2) ∧ datum=copy factor vector ∧ Fits datum :=
  ⟨i2,i3,scalar,⟨rebuilt,by rw [rebuilt]; exact fits_copy _ _⟩⟩

end Generated

#print axioms Generated.constraints
#print axioms CopyBound.test
#print axioms CopyBound.pivot
#print axioms CopyBound.no_pivot
#print axioms CopyBound.Cubic.criterion
#print axioms CopyBound.Wave.invisible
#print axioms CopyBound.Wave.single
#print axioms CopyBound.Wave.boost
#print axioms CopyBound.Nearest.exact_distance
#print axioms CopyBound.Nearest.criterion
#print axioms CopyBound.Nearest.peak_bounds
#print axioms CopyBound.Nearest.relative
#print axioms CopyBound.Nearest.peak_frame
#print axioms CopyBound.Nearest.equality
#print axioms CopyBound.sharp
#print axioms CopyBound.fields
#print axioms CopyBound.demands
