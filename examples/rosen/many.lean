-- Exact wave and/or sensor certificate. All noise bands are closed.
import PhysicsCAS.Rosen

noncomputable section
namespace Generated
open Rosen Real
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

def P (x : ℝ) := (1/6 : ℝ) * x^2
def D (x : ℝ) := (1/3 : ℝ) * x^1
def Q (x : ℝ) := (1/12 : ℝ) * x^0 + (2/9 : ℝ) * x^1 + (4/9 : ℝ) * x^2
def W (x : ℝ) := (-5/288 : ℝ) * x^0 + (-5/432 : ℝ) * x^1 + (-1/108 : ℝ) * x^2 + (1/18 : ℝ) * x^3
def DW (x : ℝ) := (-5/432 : ℝ) * x^0 + (-1/54 : ℝ) * x^1 + (1/6 : ℝ) * x^2

private theorem geometry : Envelope P D Q (3/4 : ℝ) (3/64 : ℝ) := by
  refine ⟨by norm_num [P],?_,?_,?_,by constructor <;> norm_num,?_,?_⟩
  · intro x
    convert (((hasDerivAt_id' x).fun_pow 2).const_mul (1/6 : ℝ)) using 1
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

private theorem integralTest : Average D W DW (5/288 : ℝ) := by
  refine ⟨by norm_num,?_,?_⟩
  · intro x
    convert ((((((hasDerivAt_id' x).fun_pow 0).const_mul (-5/288 : ℝ)).add (((hasDerivAt_id' x).fun_pow 1).const_mul (-5/432 : ℝ))).add (((hasDerivAt_id' x).fun_pow 2).const_mul (-1/108 : ℝ))).add (((hasDerivAt_id' x).fun_pow 3).const_mul (1/18 : ℝ))) using 1
    · rfl
    unfold DW
    ring
  · intro x
    unfold strain D W DW
    ring


theorem frequencies :
    ∀ n : ℕ, 0<n →
    ((∃ e, Solution (profile P n) (Rosen.slope D n) e) ↔ n≤4) ∧
    (n≤4 → Outcome P D (5/288 : ℝ) n) := by
  intro n hn
  have h := cutoff geometry 4 (by norm_num) (by norm_num) (by norm_num) hn
  refine ⟨h,fun u => allCounts geometry integralTest hn ?_⟩
  exact (threshold geometry hn).mp (h.mpr u)

theorem constraints :
    (∀ n : ℕ, 0<n →
    ((∃ e, Solution (profile P n) (Rosen.slope D n) e) ↔ n≤4) ∧
    (n≤4 → Outcome P D (5/288 : ℝ) n)) :=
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
