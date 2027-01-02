import PhysicsCAS.GainBox
import Mathlib.Tactic.FinCases

noncomputable section
namespace Generated
open CopyBound CopyBound.Nearest CopyBound.Wave
open scoped Matrix
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000

def window : Gain.Box := ⟨(10 : ℝ), (12 : ℝ), (-5 : ℝ), (-3 : ℝ), (4 : ℝ), (7 : ℝ)⟩

theorem constraints :
    (∀ l : ℝ, l ∈ window.readings ↔ 0 ≤ l ∧ l ≤ (12 : ℝ)/2-Real.sqrt (25 : ℝ)/4) ∧
    (window.MayFit (0 : ℝ) (19/48 : ℝ)) ∧ (¬ window.MayMiss (0 : ℝ) (19/48 : ℝ)) := by
  have v : window.Valid := by norm_num [window,Gain.Box.Valid]
  have d : ‖window.nearest‖^2 = (25 : ℝ) := by
    norm_num [window,Gain.Box.nearest,Complex.sq_norm,Complex.normSq_apply,max_def,min_def]
  obtain ⟨e,f,g⟩ := Gain.readout window v (0 : ℝ) (19/48 : ℝ) (25 : ℝ) (by norm_num) (by norm_num) d
  refine ⟨fun l => ?_,?_,?_⟩
  · simp only [e]
    norm_num [window]
  · simp only [f]
    norm_num [window]
  · simp only [g]
    norm_num [window]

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
