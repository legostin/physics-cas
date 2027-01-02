import PhysicsCAS.Beams

noncomputable section
namespace Generated
open Beam Set
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000

def observed : Set ℝ := {t | t ∈ Icc (3 : ℝ) (4 : ℝ) ∨ t ∈ Icc (0 : ℝ) (1 : ℝ) ∨ t ∈ Icc (1/2 : ℝ) (3 : ℝ) ∨ t ∈ Icc (2 : ℝ) (2 : ℝ)}

def times : List ℝ := []

def F : Finset ℝ := times.toFinset

theorem placed : Placement observed 10 F (0 : ℝ) := by
  refine ⟨times.toFinset_card_le.trans (by decide),?_,Chain.upper ?_⟩
  · intro t ht
    change t ∈ times.toFinset at ht
    rw [List.mem_toFinset] at ht
    simp [times] at ht
  refine Chain.link (0 : ℝ) (1 : ℝ) (by norm_num) (by norm_num) ?_ ?_
  · exact fun _ h => Or.inl (Or.inr (Or.inl h))
  refine Chain.link (1/2 : ℝ) (3 : ℝ) (by norm_num) (by norm_num) ?_ ?_
  · exact fun _ h => Or.inl (Or.inr (Or.inr (Or.inl h)))
  refine Chain.link (3 : ℝ) (4 : ℝ) (by norm_num) (by norm_num) ?_ ?_
  · exact fun _ h => Or.inl (Or.inl h)
  exact Chain.stop (by norm_num)

theorem constraints :
    Placement observed 10 F (0 : ℝ) ∧
    (¬Room (observed ∪ ↑F)) ∧
    (∀ D : ℝ, 0<D → ¬Ambiguous (observed ∪ ↑F) D) :=
  ⟨placed, Upper.exact placed.2.2, fun _ hd ha => Upper.exact placed.2.2 ((coverage hd).mp ha)⟩

end Generated

#print axioms Generated.constraints
#print axioms Beam.makeGate
#print axioms Beam.mirrorIntegral
#print axioms Beam.Budget.strict
#print axioms Beam.tune
#print axioms Beam.budgets
#print axioms Beam.threshold
#print axioms Beam.factorBound
#print axioms Beam.sourceSquare
#print axioms Beam.balance
#print axioms Beam.triple
#print axioms Beam.global
#print axioms Beam.clock
#print axioms Beam.Gauge.travel
#print axioms Beam.Gauge.transfer
#print axioms Beam.Gauge.noPair
#print axioms Beam.scattering
#print axioms Beam.pairs
#print axioms Beam.Twins.distinct
#print axioms Beam.family
#print axioms Beam.realize
#print axioms Beam.Realized.light
#print axioms Beam.weak
#print axioms Beam.smallParallel
#print axioms Beam.noConjugate
#print axioms Beam.Gap.zoom
#print axioms Beam.Gap.same
#print axioms Beam.compressed
#print axioms Beam.Gap.hide
#print axioms Beam.recover
#print axioms Beam.coverage
#print axioms Beam.isotropic
#print axioms Beam.single
#print axioms Beam.diagonal
#print axioms Beam.Chain.upper
#print axioms Beam.Pack.lower
#print axioms Beam.Barrier.optimal
#print axioms Beam.Barrier.test
#print axioms Beam.Upper.exact
