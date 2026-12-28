-- Checks the supplied bounds, weights, interval sums and quadratic extrema.
-- The full calendar, signal compilation and physical hypotheses are external.
import PhysicsCAS.Segment

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxRecDepth 10000

def claim0 : Prop :=
  0 < (3 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  (0:ℚ) = 0

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  (0:ℚ) = (0:ℚ) ∧
  (0:ℚ) ≤ 1

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  (0:ℚ) = (0:ℚ)

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  (0:ℚ) ≤ (0:ℚ) ∧
  (0:ℚ) ≤ (0:ℚ) ∧
  0 ≤ (0:ℚ) ∧
  (0:ℚ) ≤ 1 ∧
  ((1-(0:ℚ))*(0:ℚ)+(0:ℚ)*(0:ℚ)+(0:ℚ)*(1-(0:ℚ))*(0:ℚ)) = (0:ℚ) ∧
  0 ≤ (0:ℚ)

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  (0:ℚ)-(0:ℚ)=(0:ℚ) ∧
  (0:ℚ) ≤ (0:ℚ) ∧
  0 ≤ (0:ℚ) ∧
  (0:ℚ) ≤ (0:ℚ) ∧
  (0:ℚ)=2*(0:ℚ)*(0:ℚ)

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  (-145828990181/20000000000:ℚ) ≤ (-90686433501/20000000000:ℚ) ∧
  (-145828990181/20000000000:ℚ) ≤ (-145828990181/20000000000:ℚ) ∧
  (-90686433501/20000000000:ℚ) ≤ (-90686433501/20000000000:ℚ) ∧
  (-19420537233/2500000000:ℚ) ≤ (-145828990181/20000000000:ℚ) ∧
  (-90686433501/20000000000:ℚ) ≤ (-64937147137/20000000000:ℚ)

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

theorem constraints : ((claim0 ∧ (claim1 ∧ claim2)) ∧ ((claim3 ∧ claim4) ∧ (claim5 ∧ claim6))) :=
  ⟨⟨check0, ⟨check1, check2⟩⟩, ⟨⟨check3, check4⟩, ⟨check5, check6⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms EvolveLaw.decrease
#print axioms EvolveLaw.regular
#print axioms EvolveLaw.energy
#print axioms EvolveLaw.displacement
#print axioms EvolveLaw.tube
#print axioms EvolveLaw.residual
#print axioms EvolveLaw.potential
#print axioms EvolveLaw.readout
#print axioms EvolveLaw.moment
#print axioms EvolveLaw.charges
#print axioms EvolveLaw.contrast
#print axioms EvolveLaw.separation
#print axioms EvolveLaw.gradient
#print axioms EvolveLaw.pair
#print axioms EvolveLaw.centroid
#print axioms SegmentLaw.product
#print axioms SegmentLaw.chord
#print axioms SegmentLaw.envelope
#print axioms SegmentLaw.tangent
#print axioms SegmentLaw.transfer
#print axioms SegmentLaw.support
#print axioms SegmentLaw.minimum
#print axioms SegmentLaw.crossing
#print axioms SegmentLaw.affine
#print axioms SegmentLaw.bias
#print axioms SegmentLaw.noise
#print axioms SegmentLaw.separate
#print axioms SegmentLaw.hide
#print axioms SegmentLaw.second
