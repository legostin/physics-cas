import PhysicsCAS.Edges

noncomputable section
namespace Generated
open Beam.Edge Beam.Edge.Schedule Set
set_option maxHeartbeats 9000000
set_option maxRecDepth 10000

def model : Bounds := ⟨(5 : ℝ),(5 : ℝ),(1 : ℝ),(1 : ℝ),(2 : ℝ),(2 : ℝ)⟩

private theorem modelOk : Good model := by norm_num [Good,model]

theorem modelPossible : ∀ n : ℝ, 2≤n → (Possible model false n ↔ Pass false (6 : ℝ) n) := by
  intro n h
  rw [possible modelOk h, show easy model=(6 : ℝ) by norm_num [easy,model]]

theorem modelGuaranteed : ∀ n : ℝ, 2≤n → (Guaranteed model false n ↔ Pass false (6 : ℝ) n) := by
  intro n h
  rw [guaranteed modelOk h, show hard model=(6 : ℝ) by norm_num [hard,model]]

theorem constraints :
    (∀ n : ℝ, 2≤n → (Possible model false n ↔ Pass false (6 : ℝ) n)) ∧
    First (Possible model false) 6 ∧
    (Possible model false (6 : ℝ)) ∧
    (∀ n : ℝ, 2≤n → (Guaranteed model false n ↔ Pass false (6 : ℝ) n)) ∧
    First (Guaranteed model false) 6 ∧
    (Guaranteed model false (6 : ℝ)) :=
  ⟨modelPossible, first _ modelPossible (by decide) (by norm_num [Pass]) (by norm_num [Pass]), by rw [modelPossible _ (by norm_num)]; norm_num [Pass], modelGuaranteed, first _ modelGuaranteed (by decide) (by norm_num [Pass]) (by norm_num [Pass]), by rw [modelGuaranteed _ (by norm_num)]; norm_num [Pass]⟩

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
