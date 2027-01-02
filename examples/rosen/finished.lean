-- Exact wave and/or sensor certificate. All noise bands are closed.
import PhysicsCAS.Rosen

noncomputable section
namespace Generated
open Rosen Real
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

def curve0 (x : ℝ) := (0 : ℝ)

def curve1 (x : ℝ) := (1 : ℝ) * x^1 + (-1 : ℝ) * x^2

def score (x : ℝ) := |curve0 x - curve1 x|

private theorem partceiling0 (x : ℝ) (hl : (0 : ℝ)≤x) (hr : x≤(1/2 : ℝ)) :
    score x ≤ (1/4 : ℝ) := by
  have ha : 0≤x-(0 : ℝ) := sub_nonneg.mpr hl
  have hb : 0≤(1/2 : ℝ)-x := sub_nonneg.mpr hr
  have u0 : 0 ≤ (1/4 : ℝ) + (curve0 x - curve1 x) := by
    exact le_trans (by positivity : 0 ≤ (0 : ℝ) + (1 : ℝ) * ((1/2 : ℝ) - x)^2) (le_of_eq (by unfold curve0 curve1; ring))
  have u1 : 0 ≤ (1/4 : ℝ) - (curve0 x - curve1 x) := by
    exact le_trans (by positivity : 0 ≤ (1/4 : ℝ) + (2 : ℝ) * (x - (0 : ℝ))^1 * ((1/2 : ℝ) - x)^1 + (1 : ℝ) * (x - (0 : ℝ))^2) (le_of_eq (by unfold curve0 curve1; ring))
  have pair : |curve0 x - curve1 x| ≤ (1/4 : ℝ) := abs_le.mpr ⟨by linarith,by linarith⟩
  exact pair

private theorem partceiling1 (x : ℝ) (hl : (1/2 : ℝ)≤x) (hr : x≤(1 : ℝ)) :
    score x ≤ (1/4 : ℝ) := by
  have ha : 0≤x-(1/2 : ℝ) := sub_nonneg.mpr hl
  have hb : 0≤(1 : ℝ)-x := sub_nonneg.mpr hr
  have u0 : 0 ≤ (1/4 : ℝ) + (curve0 x - curve1 x) := by
    exact le_trans (by positivity : 0 ≤ (0 : ℝ) + (1 : ℝ) * (x - (1/2 : ℝ))^2) (le_of_eq (by unfold curve0 curve1; ring))
  have u1 : 0 ≤ (1/4 : ℝ) - (curve0 x - curve1 x) := by
    exact le_trans (by positivity : 0 ≤ (1/4 : ℝ) + (1 : ℝ) * ((1 : ℝ) - x)^2 + (2 : ℝ) * (x - (1/2 : ℝ))^1 * ((1 : ℝ) - x)^1) (le_of_eq (by unfold curve0 curve1; ring))
  have pair : |curve0 x - curve1 x| ≤ (1/4 : ℝ) := abs_le.mpr ⟨by linarith,by linarith⟩
  exact pair

theorem ceiling :
    ∀ x : ℝ, (0 : ℝ)≤x → x≤(1 : ℝ) → score x≤(1/4 : ℝ) := by
  intro x hl hr
  rcases le_total x (1/2 : ℝ) with t|t
  · exact partceiling0 x hl t
  have h1 := t
  exact partceiling1 x h1 hr

theorem point :
    (0 : ℝ)≤(1/2 : ℝ) ∧ (1/2 : ℝ)≤(1 : ℝ) ∧ (1/4 : ℝ)≤score (1/2 : ℝ) := by
  refine ⟨by norm_num,by norm_num,?_⟩
  unfold score
  exact (by norm_num [curve0,curve1,abs_of_nonneg,abs_of_nonpos])

theorem noise :
    (1/4 : ℝ)≤2*(1/6 : ℝ) := by
  norm_num

def ambiguous (x : ℝ) : Prop :=
    (∃ y : ℝ, |y-curve0 x|≤(1/6 : ℝ) ∧ |y-curve1 x|≤(1/6 : ℝ))

theorem bands :
    ∀ x, ambiguous x ↔ score x ≤ 2*(1/6 : ℝ) := by
  intro x
  simp only [ambiguous,separation,score]

theorem impossible :
    ∀ x, (0 : ℝ)≤x → x≤(1 : ℝ) → ambiguous x := by
  exact fun x hl hr => (bands x).mpr ((ceiling x hl hr).trans noise)

theorem constraints :
    (∀ x : ℝ, (0 : ℝ)≤x → x≤(1 : ℝ) → score x≤(1/4 : ℝ)) ∧
    ((0 : ℝ)≤(1/2 : ℝ) ∧ (1/2 : ℝ)≤(1 : ℝ) ∧ (1/4 : ℝ)≤score (1/2 : ℝ)) ∧
    ((1/4 : ℝ)≤2*(1/6 : ℝ)) ∧
    (∀ x, ambiguous x ↔ score x ≤ 2*(1/6 : ℝ)) ∧
    (∀ x, (0 : ℝ)≤x → x≤(1 : ℝ) → ambiguous x) :=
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
