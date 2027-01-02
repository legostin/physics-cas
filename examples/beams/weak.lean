import PhysicsCAS.Beams

noncomputable section
namespace Generated
open Beam Set
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000

def admissible (s : ℝ) := ∃ d, Budget s (1/65536 : ℝ) d

theorem margin : ∀ s : ℝ, admissible s ↔ (73014444033/2147483648 : ℝ)<s := by
  intro s
  rw [admissible, threshold (e:=(1/65536 : ℝ)) (by norm_num) (by norm_num)]
  norm_num

theorem first : admissible (35 : ℝ) ∧ ¬admissible (34 : ℝ) ∧
    (∀ j : ℕ, admissible j → 35≤j) := by
  refine ⟨(margin _).mpr (by norm_num), fun h => ?_, ?_⟩
  · have := (margin _).mp h
    norm_num at this
  intro j hj
  have l : (34 : ℝ)<(j:ℝ) := lt_of_le_of_lt (by norm_num : (34 : ℝ)≤(73014444033/2147483648 : ℝ)) ((margin _).mp hj)
  have q : 34<j := by exact_mod_cast l
  omega

theorem interval : ∀ d, Budget (35 : ℝ) (1/65536 : ℝ) d ↔ d ∈ Ico (2/33 : ℝ) (4294967296/68719476737 : ℝ) := by
  intro d
  constructor
  · rintro ⟨_,_,_,_,x,y⟩
    constructor <;> linarith
  rintro ⟨x,y⟩
  refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩ <;> linarith

theorem constraints :
    (∀ s : ℝ, admissible s ↔ (73014444033/2147483648 : ℝ)<s) ∧
    (admissible (35 : ℝ) ∧ ¬admissible (34 : ℝ) ∧ (∀ j : ℕ, admissible j → 35≤j)) ∧
    (∀ d, Budget (35 : ℝ) (1/65536 : ℝ) d ↔ d ∈ Ico (2/33 : ℝ) (4294967296/68719476737 : ℝ)) ∧
    (∃! x, x ∈ Ioc (0:ℝ) (2/33 : ℝ) ∧ output (shade (35 : ℝ)) (1/65536 : ℝ) x=prim (mean (shape (35 : ℝ)) (1/65536 : ℝ)) 1 ∧
      ∃ k E M, Realized (35 : ℝ) (1/65536 : ℝ) x (shape (35 : ℝ)) (shade (35 : ℝ)) k E M) :=
  ⟨margin, first, interval, Beam.family ((interval (2/33 : ℝ)).mpr ⟨le_rfl,by norm_num⟩)⟩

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
