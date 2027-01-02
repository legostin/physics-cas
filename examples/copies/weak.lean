import PhysicsCAS.Copies
import Mathlib.Tactic.FinCases

noncomputable section
namespace Generated
open CopyBound CopyBound.Nearest CopyBound.Wave
open scoped Matrix
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000

def d : ℂ := (⟨1, 0⟩ : ℂ)
def n : ℂ := (⟨1/4, 0⟩ : ℂ)

private theorem da : ‖d‖^2=(1 : ℝ) := by norm_num [d,Complex.sq_norm,Complex.normSq_apply]
private theorem nb : ‖n‖^2=(1/16 : ℝ) := by norm_num [n,Complex.sq_norm,Complex.normSq_apply]

private theorem classification : ¬ Fits (family d n) := by
  rw [single]
  norm_num [d,n,Complex.ext_iff]

private theorem result : Minimum (family d n) (1/4 : ℝ) (1/4 : ℝ) := by
  have h := axial_window (A:=(1 : ℝ)) (B:=(1/16 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num [gap]) d n da nb
  exact h.relax (by norm_num) (by norm_num)

def original : ℂ := (⟨1, 0⟩ : ℂ)
def frame : Prop := ∃ M : Tensor, Mᵀ*M=1 ∧ M.det=1 ∧
    M * family d original * Mᵀ = family d n

private theorem shifted : frame := by
  have h : n = (((1/2 : ℝ) : ℂ))^2*original := by
    norm_num [Complex.ext_iff,n,original,pow_succ]
  rw [frame,h]
  exact Wave.boost (1/2 : ℝ) (by norm_num) d original

theorem constraints : frame ∧ (1/2 : ℝ)^2 * power (family d n) = (25/16 : ℝ) ∧ ¬ Fits (family d n) ∧ Minimum (family d n) (1/4 : ℝ) (1/4 : ℝ) ∧ Feasible (family d n) (25/16 : ℝ) :=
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
