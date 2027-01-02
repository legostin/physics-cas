import PhysicsCAS.Copies
import Mathlib.Tactic.FinCases

noncomputable section
namespace Generated
open CopyBound CopyBound.Nearest CopyBound.Wave
open scoped Matrix
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000

def d : ℂ := (⟨1, 0⟩ : ℂ)
def n : ℂ := (⟨4, 0⟩ : ℂ)

private theorem da : ‖d‖^2=(1 : ℝ) := by norm_num [d,Complex.sq_norm,Complex.normSq_apply]
private theorem nb : ‖n‖^2=(16 : ℝ) := by norm_num [n,Complex.sq_norm,Complex.normSq_apply]

private theorem classification : ¬ Fits (family d n) := by
  rw [single]
  norm_num [d,n,Complex.ext_iff]

private theorem result : Minimum (family d n) (26738113539951975984073713363138522617060541/35472909634584282829031972807474031785672704 : ℝ) (3342264192494181286629360572725862926733775/4434113704323110296368688016799101093937152 : ℝ) := by
  have h := window (A:=(1 : ℝ)) (B:=(16 : ℝ)) (l:=(24508383953549/281474976710656 : ℝ)) (u:=(12254191976775/140737488355328 : ℝ)) (by norm_num)
    (by norm_num) (by norm_num [Nearest.Bracket,Set.mem_Icc,probe]) d n da nb
  exact h.relax (by norm_num [cost,shape,min_def]) (by norm_num [cost,shape,min_def])

def original : ℂ := (⟨1, 0⟩ : ℂ)
def frame : Prop := ∃ M : Tensor, Mᵀ*M=1 ∧ M.det=1 ∧
    M * family d original * Mᵀ = family d n

private theorem shifted : frame := by
  have h : n = (((2 : ℝ) : ℂ))^2*original := by
    norm_num [Complex.ext_iff,n,original,pow_succ]
  rw [frame,h]
  exact Wave.boost (2 : ℝ) (by norm_num) d original

theorem constraints : frame ∧ (1/2 : ℝ)^2 * power (family d n) = (35/2 : ℝ) ∧ ¬ Fits (family d n) ∧ Minimum (family d n) (26738113539951975984073713363138522617060541/35472909634584282829031972807474031785672704 : ℝ) (3342264192494181286629360572725862926733775/4434113704323110296368688016799101093937152 : ℝ) ∧ Feasible (family d n) (35/2 : ℝ) :=
  ⟨shifted,⟨by rw [power_family,da,nb]; norm_num,⟨classification,result,result.accept (by norm_num)⟩⟩⟩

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
