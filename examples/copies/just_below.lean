import PhysicsCAS.Copies
import Mathlib.Tactic.FinCases

noncomputable section
namespace Generated
open CopyBound CopyBound.Nearest CopyBound.Wave
open scoped Matrix
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000

def d : ℂ := (⟨1, 0⟩ : ℂ)
def n : ℂ := (⟨10/3, 0⟩ : ℂ)

private theorem da : ‖d‖^2=(1 : ℝ) := by norm_num [d,Complex.sq_norm,Complex.normSq_apply]
private theorem nb : ‖n‖^2=(100/9 : ℝ) := by norm_num [n,Complex.sq_norm,Complex.normSq_apply]

private theorem classification : ¬ Fits (family d n) := by
  rw [single]
  norm_num [d,n,Complex.ext_iff]

private theorem result : Minimum (family d n) (10539331308797389918818862474253102935144032398230654261977/11159291974020765800257424247083345411621399950539700043776 : ℝ) (1317416413599673740759777454404140436055651307638446704817/1394911496752595725372460397806356639904520386203162247168 : ℝ) := by
  have h := window (A:=(1 : ℝ)) (B:=(100/9 : ℝ)) (l:=(2049638230412172401/18446744073709551616 : ℝ)) (u:=(1024819115206086201/9223372036854775808 : ℝ)) (by norm_num)
    (by norm_num) (by norm_num [Nearest.Bracket,Set.mem_Icc,probe]) d n da nb
  exact h.relax (by norm_num [cost,shape,min_def]) (by norm_num [cost,shape,min_def])

theorem constraints : ¬ Fits (family d n) ∧ Minimum (family d n) (10539331308797389918818862474253102935144032398230654261977/11159291974020765800257424247083345411621399950539700043776 : ℝ) (1317416413599673740759777454404140436055651307638446704817/1394911496752595725372460397806356639904520386203162247168 : ℝ) ∧ ¬ Feasible (family d n) (2361111111111111/2500000000000000 : ℝ) :=
  ⟨classification,result,result.reject (by norm_num)⟩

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
