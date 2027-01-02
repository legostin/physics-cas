import PhysicsCAS.Edges

noncomputable section
namespace Generated
open Beam.Edge Beam.Edge.Schedule Set
set_option maxHeartbeats 9000000
set_option maxRecDepth 10000

def model : Bounds := ⟨(5 : ℝ),(11 : ℝ),(1 : ℝ),(2 : ℝ),(1 : ℝ),(3 : ℝ)⟩

private theorem modelOk : Good model := by norm_num [Good,model]

theorem modelPossible : ∀ n : ℝ, 2≤n → (Possible model false n ↔ Pass false (4 : ℝ) n) := by
  intro n h
  rw [possible modelOk h, show easy model=(4 : ℝ) by norm_num [easy,model]]

theorem modelGuaranteed : ∀ n : ℝ, 2≤n → (Guaranteed model false n ↔ Pass false (22 : ℝ) n) := by
  intro n h
  rw [guaranteed modelOk h, show hard model=(22 : ℝ) by norm_num [hard,model]]

def partP0 : Bounds := ⟨(5 : ℝ),(8 : ℝ),(1 : ℝ),(2 : ℝ),(1 : ℝ),(3 : ℝ)⟩

private theorem partP0Ok : Good partP0 := by norm_num [Good,partP0]

theorem partP0Possible : ∀ n : ℝ, 2≤n → (Possible partP0 false n ↔ Pass false (4 : ℝ) n) := by
  intro n h
  rw [possible partP0Ok h, show easy partP0=(4 : ℝ) by norm_num [easy,partP0]]

theorem partP0Guaranteed : ∀ n : ℝ, 2≤n → (Guaranteed partP0 false n ↔ Pass false (16 : ℝ) n) := by
  intro n h
  rw [guaranteed partP0Ok h, show hard partP0=(16 : ℝ) by norm_num [hard,partP0]]

def partP1 : Bounds := ⟨(8 : ℝ),(11 : ℝ),(1 : ℝ),(2 : ℝ),(1 : ℝ),(3 : ℝ)⟩

private theorem partP1Ok : Good partP1 := by norm_num [Good,partP1]

theorem partP1Possible : ∀ n : ℝ, 2≤n → (Possible partP1 false n ↔ Pass false (6 : ℝ) n) := by
  intro n h
  rw [possible partP1Ok h, show easy partP1=(6 : ℝ) by norm_num [easy,partP1]]

theorem partP1Guaranteed : ∀ n : ℝ, 2≤n → (Guaranteed partP1 false n ↔ Pass false (22 : ℝ) n) := by
  intro n h
  rw [guaranteed partP1Ok h, show hard partP1=(22 : ℝ) by norm_num [hard,partP1]]

def partQ0 : Bounds := ⟨(5 : ℝ),(11 : ℝ),(1 : ℝ),(3/2 : ℝ),(1 : ℝ),(3 : ℝ)⟩

private theorem partQ0Ok : Good partQ0 := by norm_num [Good,partQ0]

theorem partQ0Possible : ∀ n : ℝ, 2≤n → (Possible partQ0 false n ↔ Pass false (13/3 : ℝ) n) := by
  intro n h
  rw [possible partQ0Ok h, show easy partQ0=(13/3 : ℝ) by norm_num [easy,partQ0]]

theorem partQ0Guaranteed : ∀ n : ℝ, 2≤n → (Guaranteed partQ0 false n ↔ Pass false (22 : ℝ) n) := by
  intro n h
  rw [guaranteed partQ0Ok h, show hard partQ0=(22 : ℝ) by norm_num [hard,partQ0]]

def partQ1 : Bounds := ⟨(5 : ℝ),(11 : ℝ),(3/2 : ℝ),(2 : ℝ),(1 : ℝ),(3 : ℝ)⟩

private theorem partQ1Ok : Good partQ1 := by norm_num [Good,partQ1]

theorem partQ1Possible : ∀ n : ℝ, 2≤n → (Possible partQ1 false n ↔ Pass false (4 : ℝ) n) := by
  intro n h
  rw [possible partQ1Ok h, show easy partQ1=(4 : ℝ) by norm_num [easy,partQ1]]

theorem partQ1Guaranteed : ∀ n : ℝ, 2≤n → (Guaranteed partQ1 false n ↔ Pass false (21 : ℝ) n) := by
  intro n h
  rw [guaranteed partQ1Ok h, show hard partQ1=(21 : ℝ) by norm_num [hard,partQ1]]

def partR0 : Bounds := ⟨(5 : ℝ),(11 : ℝ),(1 : ℝ),(2 : ℝ),(1 : ℝ),(2 : ℝ)⟩

private theorem partR0Ok : Good partR0 := by norm_num [Good,partR0]

theorem partR0Possible : ∀ n : ℝ, 2≤n → (Possible partR0 false n ↔ Pass false (5 : ℝ) n) := by
  intro n h
  rw [possible partR0Ok h, show easy partR0=(5 : ℝ) by norm_num [easy,partR0]]

theorem partR0Guaranteed : ∀ n : ℝ, 2≤n → (Guaranteed partR0 false n ↔ Pass false (22 : ℝ) n) := by
  intro n h
  rw [guaranteed partR0Ok h, show hard partR0=(22 : ℝ) by norm_num [hard,partR0]]

def partR1 : Bounds := ⟨(5 : ℝ),(11 : ℝ),(1 : ℝ),(2 : ℝ),(2 : ℝ),(3 : ℝ)⟩

private theorem partR1Ok : Good partR1 := by norm_num [Good,partR1]

theorem partR1Possible : ∀ n : ℝ, 2≤n → (Possible partR1 false n ↔ Pass false (4 : ℝ) n) := by
  intro n h
  rw [possible partR1Ok h, show easy partR1=(4 : ℝ) by norm_num [easy,partR1]]

theorem partR1Guaranteed : ∀ n : ℝ, 2≤n → (Guaranteed partR1 false n ↔ Pass false (12 : ℝ) n) := by
  intro n h
  rw [guaranteed partR1Ok h, show hard partR1=(12 : ℝ) by norm_num [hard,partR1]]

theorem constraints :
    (∀ n : ℝ, 2≤n → (Possible model false n ↔ Pass false (4 : ℝ) n)) ∧
    First (Possible model false) 4 ∧
    (Possible model false (6 : ℝ)) ∧
    (∀ n : ℝ, 2≤n → (Guaranteed model false n ↔ Pass false (22 : ℝ) n)) ∧
    First (Guaranteed model false) 22 ∧
    (¬ Guaranteed model false (6 : ℝ)) ∧
    (∀ n : ℝ, 2≤n → (Possible partP0 false n ↔ Pass false (4 : ℝ) n)) ∧
    First (Possible partP0 false) 4 ∧
    (∀ n : ℝ, 2≤n → (Guaranteed partP0 false n ↔ Pass false (16 : ℝ) n)) ∧
    First (Guaranteed partP0 false) 16 ∧
    (∀ n : ℝ, 2≤n → (Possible partP1 false n ↔ Pass false (6 : ℝ) n)) ∧
    First (Possible partP1 false) 6 ∧
    (∀ n : ℝ, 2≤n → (Guaranteed partP1 false n ↔ Pass false (22 : ℝ) n)) ∧
    First (Guaranteed partP1 false) 22 ∧
    (∀ n : ℝ, 2≤n → (Possible partQ0 false n ↔ Pass false (13/3 : ℝ) n)) ∧
    First (Possible partQ0 false) 5 ∧
    (∀ n : ℝ, 2≤n → (Guaranteed partQ0 false n ↔ Pass false (22 : ℝ) n)) ∧
    First (Guaranteed partQ0 false) 22 ∧
    (∀ n : ℝ, 2≤n → (Possible partQ1 false n ↔ Pass false (4 : ℝ) n)) ∧
    First (Possible partQ1 false) 4 ∧
    (∀ n : ℝ, 2≤n → (Guaranteed partQ1 false n ↔ Pass false (21 : ℝ) n)) ∧
    First (Guaranteed partQ1 false) 21 ∧
    (∀ n : ℝ, 2≤n → (Possible partR0 false n ↔ Pass false (5 : ℝ) n)) ∧
    First (Possible partR0 false) 5 ∧
    (∀ n : ℝ, 2≤n → (Guaranteed partR0 false n ↔ Pass false (22 : ℝ) n)) ∧
    First (Guaranteed partR0 false) 22 ∧
    (∀ n : ℝ, 2≤n → (Possible partR1 false n ↔ Pass false (4 : ℝ) n)) ∧
    First (Possible partR1 false) 4 ∧
    (∀ n : ℝ, 2≤n → (Guaranteed partR1 false n ↔ Pass false (12 : ℝ) n)) ∧
    First (Guaranteed partR1 false) 12 :=
  ⟨modelPossible, first _ modelPossible (by decide) (by norm_num [Pass]) (by norm_num [Pass]), by rw [modelPossible _ (by norm_num)]; norm_num [Pass], modelGuaranteed, first _ modelGuaranteed (by decide) (by norm_num [Pass]) (by norm_num [Pass]), by rw [modelGuaranteed _ (by norm_num)]; norm_num [Pass], partP0Possible, first _ partP0Possible (by decide) (by norm_num [Pass]) (by norm_num [Pass]), partP0Guaranteed, first _ partP0Guaranteed (by decide) (by norm_num [Pass]) (by norm_num [Pass]), partP1Possible, first _ partP1Possible (by decide) (by norm_num [Pass]) (by norm_num [Pass]), partP1Guaranteed, first _ partP1Guaranteed (by decide) (by norm_num [Pass]) (by norm_num [Pass]), partQ0Possible, first _ partQ0Possible (by decide) (by norm_num [Pass]) (by norm_num [Pass]), partQ0Guaranteed, first _ partQ0Guaranteed (by decide) (by norm_num [Pass]) (by norm_num [Pass]), partQ1Possible, first _ partQ1Possible (by decide) (by norm_num [Pass]) (by norm_num [Pass]), partQ1Guaranteed, first _ partQ1Guaranteed (by decide) (by norm_num [Pass]) (by norm_num [Pass]), partR0Possible, first _ partR0Possible (by decide) (by norm_num [Pass]) (by norm_num [Pass]), partR0Guaranteed, first _ partR0Guaranteed (by decide) (by norm_num [Pass]) (by norm_num [Pass]), partR1Possible, first _ partR1Possible (by decide) (by norm_num [Pass]) (by norm_num [Pass]), partR1Guaranteed, first _ partR1Guaranteed (by decide) (by norm_num [Pass]) (by norm_num [Pass])⟩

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
