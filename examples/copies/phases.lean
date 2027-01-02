import PhysicsCAS.Copies
import Mathlib.Tactic.FinCases

noncomputable section
namespace Generated
open CopyBound CopyBound.Nearest CopyBound.Wave
open scoped Matrix
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000

def d : ℂ := (⟨1, -1⟩ : ℂ)
def n : ℂ := (⟨2, 3/5⟩ : ℂ)

private theorem da : ‖d‖^2=(2 : ℝ) := by norm_num [d,Complex.sq_norm,Complex.normSq_apply]
private theorem nb : ‖n‖^2=(109/25 : ℝ) := by norm_num [n,Complex.sq_norm,Complex.normSq_apply]

private theorem classification : ¬ Fits (family d n) := by
  rw [single]
  norm_num [d,n,Complex.ext_iff]

private theorem result : Minimum (family d n) (18280941019828500986264472666521727984444369/4571579112439073877806036517567126009020416 : ℝ) (146247528158631190621250651183357795219737731/36572632899513021483895910251041867601805312 : ℝ) := by
  have h := window (A:=(2 : ℝ)) (B:=(109/25 : ℝ)) (l:=(38048963500953/140737488355328 : ℝ)) (u:=(76097927001907/281474976710656 : ℝ)) (by norm_num)
    (by norm_num) (by norm_num [Nearest.Bracket,Set.mem_Icc,probe]) d n da nb
  exact h.relax (by norm_num [cost,shape,min_def]) (by norm_num [cost,shape,min_def])

theorem constraints : ¬ Fits (family d n) ∧ Minimum (family d n) (18280941019828500986264472666521727984444369/4571579112439073877806036517567126009020416 : ℝ) (146247528158631190621250651183357795219737731/36572632899513021483895910251041867601805312 : ℝ) :=
  ⟨classification,result⟩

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
