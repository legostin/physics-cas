import PhysicsCAS.Edges

noncomputable section
namespace Generated
open Beam.Edge Beam.Edge.Schedule Set
set_option maxHeartbeats 9000000
set_option maxRecDepth 10000

private theorem positive : 0<(1/65536 : ℝ) := by norm_num

private theorem small : (1/65536 : ℝ)≤1 := by norm_num

private theorem base : 2≤(116138601 : ℝ) := by norm_num

theorem constraints :
    (∀ j : ℕ, 0<j → (((∃ a, Match j (1/65536 : ℝ) a) ↔ 3≤j) ∧ ((∃! a, Solution j (1/65536 : ℝ) a) ↔ 3≤j))) ∧
    Window (1/65536 : ℝ) (1/1000000000 : ℝ) 63147180 116138601 ∧
    (∀ u : ℝ, 2≤u → ((∃! a, Match u (1/65536 : ℝ) a) ↔ critical (1/65536 : ℝ)≤u)) ∧
    (∀ u : ℝ, 2≤u → ((∃! a, Solution u (1/65536 : ℝ) a) ↔ critical (1/65536 : ℝ)<u)) ∧
    (critical (1/65536 : ℝ) ∈ Ioc 2 (738734374919/257698037760 : ℝ)) ∧
    (∀ a, a≤(1/1000000000 : ℝ) → Match (116138601 : ℝ) (1/65536 : ℝ) a → a ∈ Icc (1454911/2675833344000000 : ℝ) (3211/3211000012800 : ℝ)) ∧
    (∃! a, a≤(1/1000000000 : ℝ) ∧ Solution (116138601 : ℝ) (1/65536 : ℝ) a) :=
  ⟨integer positive small, window positive small (by norm_num) 63147180 116138601 (by norm_num [low]) (by norm_num) (by norm_num [high]), fun _ h => realThreshold h positive small, fun _ h => smoothThreshold h positive small, by simpa only [show (1:ℝ)+7*(16+(1/65536 : ℝ)^2)/60=(738734374919/257698037760 : ℝ) by norm_num] using criticalRange positive small, by have h := closedBox base positive small (1/1000000000 : ℝ); norm_num [low, high, min_def] at h ⊢; exact h, guarantee base positive small (by norm_num) (by norm_num [high])⟩

end Generated

#print axioms Generated.constraints
#print axioms Beam.Edge.below
#print axioms Beam.Edge.above
#print axioms Beam.Edge.trueMass
#print axioms Beam.Edge.moment
#print axioms Beam.Edge.rampMirror
#print axioms Beam.Edge.area
#print axioms Beam.Edge.second
#print axioms Beam.Edge.sandwich
#print axioms Beam.Edge.measured
#print axioms Beam.Edge.excess
#print axioms Beam.Edge.root
#print axioms Beam.Edge.unitImpossible
#print axioms Beam.Edge.impossible
#print axioms Beam.Edge.peakRange
#print axioms Beam.Edge.attained
#print axioms Beam.Edge.realCap
#print axioms Beam.Edge.realThreshold
#print axioms Beam.Edge.smoothThreshold
#print axioms Beam.Edge.integer
#print axioms Beam.Edge.criticalRange
#print axioms Beam.Edge.atBoundary
#print axioms Beam.Edge.inverse
#print axioms Beam.Edge.rateLaw
#print axioms Beam.Edge.fullTest
#print axioms Beam.Edge.capped
#print axioms Beam.Edge.window
#print axioms Beam.Edge.guarantee
#print axioms Beam.Edge.ruledOut
#print axioms Beam.Edge.Schedule.possible
#print axioms Beam.Edge.Schedule.guaranteed
#print axioms Beam.Edge.Schedule.first
#print axioms Beam.Edge.fence
#print axioms Beam.Edge.aboveFence
#print axioms Beam.Edge.belowFence
#print axioms Beam.Regular.realize
#print axioms Beam.Twins.distinct
