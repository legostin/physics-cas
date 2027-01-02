import PhysicsCAS.Copies
import Mathlib.Tactic.FinCases

noncomputable section
namespace Generated
open CopyBound CopyBound.Nearest CopyBound.Wave
open scoped Matrix
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000

def d : ℂ := (⟨1, 0⟩ : ℂ)
def n : ℂ := (⟨1, 0⟩ : ℂ)

private theorem da : ‖d‖^2=(1 : ℝ) := by norm_num [d,Complex.sq_norm,Complex.normSq_apply]
private theorem nb : ‖n‖^2=(1 : ℝ) := by norm_num [n,Complex.sq_norm,Complex.normSq_apply]

private theorem classification : ¬ Fits (family d n) := by
  rw [single]
  norm_num [d,n,Complex.ext_iff]

private theorem result : Minimum (family d n) (252105981019211080295693964313632100087240815/99961762620977342854411528323818677312946176 : ℝ) (492394494178154836774981890930530248240581/195237817619098338466597846146942551195648 : ℝ) := by
  have h := window (A:=(1 : ℝ)) (B:=(1 : ℝ)) (l:=(104819167959335/281474976710656 : ℝ)) (u:=(13102395994917/35184372088832 : ℝ)) (by norm_num)
    (by norm_num) (by norm_num [Nearest.Bracket,Set.mem_Icc,probe]) d n da nb
  exact h.relax (by norm_num [cost,shape,min_def]) (by norm_num [cost,shape,min_def])

theorem constraints : (1/2 : ℝ)^2 * power (family d n) = (5/2 : ℝ) ∧ ¬ Fits (family d n) ∧ Minimum (family d n) (252105981019211080295693964313632100087240815/99961762620977342854411528323818677312946176 : ℝ) (492394494178154836774981890930530248240581/195237817619098338466597846146942551195648 : ℝ) ∧ ¬ Feasible (family d n) (5/2 : ℝ) :=
  ⟨by rw [power_family,da,nb]; norm_num,⟨classification,result,result.reject (by norm_num)⟩⟩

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
