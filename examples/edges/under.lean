import PhysicsCAS.Edges

noncomputable section
namespace Generated
open Beam.Edge Beam.Edge.Schedule Set
set_option maxHeartbeats 9000000
set_option maxRecDepth 10000

def model : Bounds := ⟨(794595896765526379/13107200000000000000 : ℝ),(7946474540632902681/131072000000000000000 : ℝ),(6245677816603559293/131072000000000000000 : ℝ),(12491478313772633687/262144000000000000000 : ℝ),(95987327585771/1000000000000000 : ℝ),(95987339891871/1000000000000000 : ℝ)⟩

private theorem good : Good model := by norm_num [Good,model]

private theorem positive : 0<(1 : ℝ) := by norm_num

private theorem small : (1 : ℝ)≤1 := by norm_num

private theorem leftEnd : easy model=(9520981616717508439/4193750871435771904 : ℝ) := by norm_num [easy,model]

private theorem rightEnd : hard model=(3570511931337879975/1572656375165272064 : ℝ) := by norm_num [hard,model]

theorem constraints :
    (Measured (1 : ℝ) model → critical (1 : ℝ) ∈ Icc (9520981616717508439/4193750871435771904 : ℝ) (3570511931337879975/1572656375165272064 : ℝ)) ∧
    (∀ n : ℝ, 2≤n → ((∃! a, Match n (1 : ℝ) a) ↔ critical (1 : ℝ)≤n)) ∧
    (∀ n : ℝ, 2≤n → ((∃! a, Solution n (1 : ℝ) a) ↔ critical (1 : ℝ)<n)) ∧
    (Measured (1 : ℝ) model → ¬∃ a, Match (227/100 : ℝ) (1 : ℝ) a) :=
  ⟨fun h => by rw [←leftEnd,←rightEnd]; exact fence positive small good h, fun _ h => realThreshold h positive small, fun _ h => smoothThreshold h positive small, fun h => belowFence positive small good h (by norm_num) (by rw [leftEnd]; norm_num)⟩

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
