-- Exact wave and/or sensor certificate. All noise bands are closed.
import PhysicsCAS.Rosen

noncomputable section
namespace Generated
open Rosen Real
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

def P (x : ℝ) := (1 : ℝ) * x^1
def D (x : ℝ) := (1 : ℝ) * x^0
def Q (x : ℝ) := (4 : ℝ) * x^0
def W (x : ℝ) := (-1/2 : ℝ) * x^0 + (1 : ℝ) * x^1
def DW (x : ℝ) := (1 : ℝ) * x^0

private theorem geometry : Envelope P D Q (1/2 : ℝ) (1 : ℝ) := by
  refine ⟨by norm_num [P],?_,?_,?_,by constructor <;> norm_num,?_,?_⟩
  · intro x
    convert (((hasDerivAt_id' x).fun_pow 1).const_mul (1 : ℝ)) using 1
    · rfl
    unfold D
    ring
  · unfold D
    fun_prop
  · unfold Q
    fun_prop
  · intro x
    unfold strain D Q
    ring
  · intro x hx
    have : 0≤x := hx.1
    unfold Q
    positivity

private theorem integralTest : Average D W DW (1/2 : ℝ) := by
  refine ⟨by norm_num,?_,?_⟩
  · intro x
    convert ((((hasDerivAt_id' x).fun_pow 0).const_mul (-1/2 : ℝ)).add (((hasDerivAt_id' x).fun_pow 1).const_mul (1 : ℝ))) using 1
    · rfl
    unfold DW
    ring
  · intro x
    unfold strain D W DW
    ring


theorem frequencies :
    ∀ n : ℕ, 0<n →
    ((∃ e, Solution (profile P n) (Rosen.slope D n) e) ↔ n≤1) ∧
    (n≤1 → Outcome P D (1/2 : ℝ) n) := by
  intro n hn
  have h := cutoff geometry 1 (by norm_num) (by norm_num) (by norm_num) hn
  refine ⟨h,fun u => allCounts geometry integralTest hn ?_⟩
  exact (threshold geometry hn).mp (h.mpr u)

theorem constraints :
    (∀ n : ℕ, 0<n →
    ((∃ e, Solution (profile P n) (Rosen.slope D n) e) ↔ n≤1) ∧
    (n≤1 → Outcome P D (1/2 : ℝ) n)) :=
  frequencies

end Generated

#print axioms Generated.constraints
#print axioms Rosen.inverse
#print axioms Rosen.torsion
#print axioms Rosen.compatible
#print axioms Rosen.curvature
#print axioms Rosen.solve
#print axioms Rosen.necessary
#print axioms Rosen.firstIntegrals
#print axioms Rosen.velocity
#print axioms Rosen.tracks
#print axioms Rosen.initial
#print axioms Rosen.readout
#print axioms Rosen.transfer
#print axioms Rosen.threshold
#print axioms Rosen.meanValue
#print axioms Rosen.allCounts
#print axioms Rosen.distinct
#print axioms Rosen.unfoldClock
#print axioms Rosen.convertStep
#print axioms Rosen.geodesic
#print axioms Rosen.trajectory
#print axioms Rosen.crossing
#print axioms Rosen.stage
#print axioms Rosen.focusing
#print axioms Rosen.prediction
#print axioms Rosen.separation
#print axioms Rosen.adjacent
#print axioms Rosen.isolatedPeak
