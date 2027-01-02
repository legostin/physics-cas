-- Exact wave and/or sensor certificate. All noise bands are closed.
import PhysicsCAS.Rosen

noncomputable section
namespace Generated
open Rosen Real
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

def curve0 (x : ℝ) := (1 : ℝ) * x^1

def curve1 (x : ℝ) := (0 : ℝ)

def curve2 (x : ℝ) := (1 : ℝ) * x^0

def score (x : ℝ) := min |curve0 x - curve1 x| (min |curve0 x - curve2 x| (|curve1 x - curve2 x|))

private theorem partceiling0 (x : ℝ) (hl : (0 : ℝ)≤x) (hr : x≤(1/4 : ℝ)) :
    score x ≤ (1/4 : ℝ) := by
  have ha : 0≤x-(0 : ℝ) := sub_nonneg.mpr hl
  have hb : 0≤(1/4 : ℝ)-x := sub_nonneg.mpr hr
  have u0 : 0 ≤ (1/4 : ℝ) + (curve0 x - curve1 x) := by
    exact le_trans (by positivity : 0 ≤ (1/4 : ℝ) + (1 : ℝ) * (x - (0 : ℝ))^1) (le_of_eq (by unfold curve0 curve1; ring))
  have u1 : 0 ≤ (1/4 : ℝ) - (curve0 x - curve1 x) := by
    exact le_trans (by positivity : 0 ≤ (0 : ℝ) + (1 : ℝ) * ((1/4 : ℝ) - x)^1) (le_of_eq (by unfold curve0 curve1; ring))
  have pair : |curve0 x - curve1 x| ≤ (1/4 : ℝ) := abs_le.mpr ⟨by linarith,by linarith⟩
  exact (min_le_of_left_le pair)

theorem ceiling :
    ∀ x : ℝ, (0 : ℝ)≤x → x≤(1/4 : ℝ) → score x≤(1/4 : ℝ) := by
  intro x hl hr
  exact partceiling0 x hl hr

theorem point :
    (0 : ℝ)≤(1/4 : ℝ) ∧ (1/4 : ℝ)≤(1/4 : ℝ) ∧ (1/4 : ℝ)≤score (1/4 : ℝ) := by
  refine ⟨by norm_num,by norm_num,?_⟩
  unfold score
  exact (le_min (by norm_num [curve0,curve1,abs_of_nonneg,abs_of_nonpos])
    (le_min (by norm_num [curve0,curve2,abs_of_nonneg,abs_of_nonpos])
    (by norm_num [curve1,curve2,abs_of_nonneg,abs_of_nonpos])))

theorem noise :
    (1/4 : ℝ)≤2*(1/5 : ℝ) := by
  norm_num

def ambiguous (x : ℝ) : Prop :=
    (∃ y : ℝ, |y-curve0 x|≤(1/5 : ℝ) ∧ |y-curve1 x|≤(1/5 : ℝ)) ∨
    (∃ y : ℝ, |y-curve0 x|≤(1/5 : ℝ) ∧ |y-curve2 x|≤(1/5 : ℝ)) ∨
    (∃ y : ℝ, |y-curve1 x|≤(1/5 : ℝ) ∧ |y-curve2 x|≤(1/5 : ℝ))

theorem bands :
    ∀ x, ambiguous x ↔ score x ≤ 2*(1/5 : ℝ) := by
  intro x
  simp only [ambiguous,separation,score,min_le_iff]

theorem impossible :
    ∀ x, (0 : ℝ)≤x → x≤(1/4 : ℝ) → ambiguous x := by
  exact fun x hl hr => (bands x).mpr ((ceiling x hl hr).trans noise)

theorem constraints :
    (∀ x : ℝ, (0 : ℝ)≤x → x≤(1/4 : ℝ) → score x≤(1/4 : ℝ)) ∧
    ((0 : ℝ)≤(1/4 : ℝ) ∧ (1/4 : ℝ)≤(1/4 : ℝ) ∧ (1/4 : ℝ)≤score (1/4 : ℝ)) ∧
    ((1/4 : ℝ)≤2*(1/5 : ℝ)) ∧
    (∀ x, ambiguous x ↔ score x ≤ 2*(1/5 : ℝ)) ∧
    (∀ x, (0 : ℝ)≤x → x≤(1/4 : ℝ) → ambiguous x) :=
  ⟨ceiling, point, noise, bands, impossible⟩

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
