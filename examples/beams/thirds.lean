import PhysicsCAS.Beams

noncomputable section
namespace Generated
open Beam Set
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000

def observed : Set ℝ := ∅

def times : List ℝ := [(4/3 : ℝ),(8/3 : ℝ)]

def F : Finset ℝ := times.toFinset

theorem placed : Placement observed 2 F (4/3 : ℝ) := by
  refine ⟨times.toFinset_card_le.trans (by decide),?_,Chain.upper ?_⟩
  · intro t ht
    change t ∈ times.toFinset at ht
    rw [List.mem_toFinset] at ht
    simp only [times,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl <;> constructor <;> norm_num
  refine Chain.link (4/3 : ℝ) (4/3 : ℝ) (by norm_num) (by norm_num) ?_ ?_
  · exact sensor (F:=times) (4/3 : ℝ) (by simp [times])
  refine Chain.link (8/3 : ℝ) (8/3 : ℝ) (by norm_num) (by norm_num) ?_ ?_
  · exact sensor (F:=times) (8/3 : ℝ) (by simp [times])
  exact Chain.stop (by norm_num)

private theorem gap0 : ∀ t ∈ observed, outsideGap (0 : ℝ) (4 : ℝ) t := by
  intro t h
  exact False.elim h

theorem unavoidable : Barrier observed 2 (4/3 : ℝ) := by
  apply Pack.lower
  refine Pack.slot (0 : ℝ) (4/3 : ℝ) (by norm_num) (by constructor <;> norm_num) (by norm_num) ?_ ?_
  · intro t ht
    rcases gap0 t ht with h|h
    · exact Or.inl (h.trans (by norm_num))
    exact Or.inr (le_trans (by norm_num) h)
  refine Pack.slot (4/3 : ℝ) (8/3 : ℝ) (by norm_num) (by constructor <;> norm_num) (by norm_num) ?_ ?_
  · intro t ht
    rcases gap0 t ht with h|h
    · exact Or.inl (h.trans (by norm_num))
    exact Or.inr (le_trans (by norm_num) h)
  refine Pack.slot (8/3 : ℝ) (4 : ℝ) (by norm_num) (by constructor <;> norm_num) (by norm_num) ?_ ?_
  · intro t ht
    rcases gap0 t ht with h|h
    · exact Or.inl (h.trans (by norm_num))
    exact Or.inr (le_trans (by norm_num) h)
  exact Pack.nil

theorem spot : Missing (observed ∪ ↑F) (0 : ℝ) (4/3 : ℝ) := by
  refine ⟨by constructor <;> norm_num,?_⟩
  intro t ht
  rcases ht with h|h
  · rcases gap0 t h with h|h
    · exact Or.inl (h.trans (by norm_num))
    exact Or.inr (le_trans (by norm_num) h)
  change t ∈ F at h
  simp only [F,List.mem_toFinset,times,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> norm_num [outsideGap]

theorem constraints :
    Placement observed 2 F (4/3 : ℝ) ∧
    Barrier observed 2 (4/3 : ℝ) ∧
    (∀ G : Finset ℝ, ∀ u : ℝ, Placement observed 2 G u → (4/3 : ℝ)≤u) ∧
    (∀ G : Finset ℝ, G.card≤2 → ∀ D : ℝ, 0<D → Ambiguous (observed ∪ ↑G) D) ∧
    Missing (observed ∪ ↑F) (0 : ℝ) (4/3 : ℝ) ∧
    ((4/3 : ℝ)-(0 : ℝ)=(4/3 : ℝ)) ∧
    (∀ D : ℝ, 0<D → ∃ k E, Hidden (0 : ℝ) (4/3 : ℝ) D k E) :=
  ⟨placed, unavoidable, fun _ _ => unavoidable.optimal, fun G k _ h => unavoidable.test G k h, spot, by norm_num, fun _ h => spot.1.hide h⟩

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
