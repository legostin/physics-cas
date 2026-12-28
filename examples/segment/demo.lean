-- Checks the supplied bounds, weights, interval sums and quadratic extrema.
-- The full calendar, signal compilation and physical hypotheses are external.
import PhysicsCAS.Segment

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxRecDepth 10000

def claim0 : Prop :=
  0 < (13 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  ((-1/7:ℚ) + (1/2:ℚ) + (-5/14:ℚ)) = 0

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  ((-1/7:ℚ)*(-3:ℚ) + (1/2:ℚ)*(-1/2:ℚ) + (-5/14:ℚ)*(1/2:ℚ)) = 0

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  ((1/7:ℚ)*(1:ℚ) + (1/2:ℚ)*(1:ℚ) + (5/14:ℚ)*(1:ℚ)) = (1:ℚ) ∧
  (1:ℚ) ≤ 1

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  ((-1/7:ℚ)*(2489630651/10000000000:ℚ) + (1/2:ℚ)*(6339796049/10000000000:ℚ) + (-5/14:ℚ)*(-6339796049/10000000000:ℚ)) = (35549145643/70000000000:ℚ)

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  ((-1/7:ℚ)*(2321586699/10000000000:ℚ) + (1/2:ℚ)*(1329239959/2000000000:ℚ) + (-5/14:ℚ)*(-1329239959/2000000000:ℚ)) = (37555612071/70000000000:ℚ)

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  ((-1/7:ℚ)*(608573829/2000000000:ℚ) + (1/2:ℚ)*(7748652377/10000000000:ℚ) + (-5/14:ℚ)*(-7748652377/10000000000:ℚ)) = (43449045117/70000000000:ℚ)

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  ((-1/7:ℚ)*(88672113/312500000:ℚ) + (1/2:ℚ)*(8123120321/10000000000:ℚ) + (-5/14:ℚ)*(-8123120321/10000000000:ℚ)) = (655731633/1000000000:ℚ)

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  ((-1/7:ℚ)*(0:ℚ) + (1/2:ℚ)*(0:ℚ) + (-5/14:ℚ)*(0:ℚ)) = (0:ℚ)

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

def claim9 : Prop :=
  (35549145643/70000000000:ℚ) ≤ (35549145643/70000000000:ℚ) ∧
  (35549145643/70000000000:ℚ) ≤ (43449045117/70000000000:ℚ) ∧
  0 ≤ (0:ℚ) ∧
  (0:ℚ) ≤ 1 ∧
  ((1-(0:ℚ))*(35549145643/70000000000:ℚ)+(0:ℚ)*(43449045117/70000000000:ℚ)+(0:ℚ)*(1-(0:ℚ))*(0:ℚ)) = (35549145643/70000000000:ℚ) ∧
  0 ≤ (0:ℚ)

private theorem check9 : claim9 := by
  unfold claim9
  decide +kernel

def claim10 : Prop :=
  (-655731633/1000000000:ℚ) ≤ (-37555612071/70000000000:ℚ) ∧
  (-655731633/1000000000:ℚ) ≤ (-655731633/1000000000:ℚ) ∧
  0 ≤ (1:ℚ) ∧
  (1:ℚ) ≤ 1 ∧
  ((1-(1:ℚ))*(-37555612071/70000000000:ℚ)+(1:ℚ)*(-655731633/1000000000:ℚ)+(1:ℚ)*(1-(1:ℚ))*(0:ℚ)) = (-655731633/1000000000:ℚ) ∧
  0 ≤ (0:ℚ)

private theorem check10 : claim10 := by
  unfold claim10
  decide +kernel

def claim11 : Prop :=
  ((-1/7:ℚ)*(-2450573441/10000000000:ℚ) + (1/2:ℚ)*(-3507711707/5000000000:ℚ) + (-5/14:ℚ)*(3507711707/5000000000:ℚ)) = (-5663138149/10000000000:ℚ)

private theorem check11 : claim11 := by
  unfold claim11
  decide +kernel

def claim12 : Prop :=
  ((-1/7:ℚ)*(-2627933761/10000000000:ℚ) + (1/2:ℚ)*(-1673004161/2500000000:ℚ) + (-5/14:ℚ)*(1673004161/2500000000:ℚ)) = (-37524166103/70000000000:ℚ)

private theorem check12 : claim12 := by
  unfold claim12
  decide +kernel

def claim13 : Prop :=
  ((-1/7:ℚ)*(-27085339/100000000:ℚ) + (1/2:ℚ)*(-7753883677/10000000000:ℚ) + (-5/14:ℚ)*(7753883677/10000000000:ℚ)) = (-21907384081/35000000000:ℚ)

private theorem check13 : claim13 := by
  unfold claim13
  decide +kernel

def claim14 : Prop :=
  ((-1/7:ℚ)*(-181534563/625000000:ℚ) + (1/2:ℚ)*(-924555601/1250000000:ℚ) + (-5/14:ℚ)*(924555601/1250000000:ℚ)) = (-32401653/54687500:ℚ)

private theorem check14 : claim14 := by
  unfold claim14
  decide +kernel

def claim15 : Prop :=
  (-21907384081/35000000000:ℚ) ≤ (-5663138149/10000000000:ℚ) ∧
  (-21907384081/35000000000:ℚ) ≤ (-21907384081/35000000000:ℚ) ∧
  0 ≤ (1:ℚ) ∧
  (1:ℚ) ≤ 1 ∧
  ((1-(1:ℚ))*(-5663138149/10000000000:ℚ)+(1:ℚ)*(-21907384081/35000000000:ℚ)+(1:ℚ)*(1-(1:ℚ))*(0:ℚ)) = (-21907384081/35000000000:ℚ) ∧
  0 ≤ (0:ℚ)

private theorem check15 : claim15 := by
  unfold claim15
  decide +kernel

def claim16 : Prop :=
  (37524166103/70000000000:ℚ) ≤ (37524166103/70000000000:ℚ) ∧
  (37524166103/70000000000:ℚ) ≤ (32401653/54687500:ℚ) ∧
  0 ≤ (0:ℚ) ∧
  (0:ℚ) ≤ 1 ∧
  ((1-(0:ℚ))*(37524166103/70000000000:ℚ)+(0:ℚ)*(32401653/54687500:ℚ)+(0:ℚ)*(1-(0:ℚ))*(0:ℚ)) = (37524166103/70000000000:ℚ) ∧
  0 ≤ (0:ℚ)

private theorem check16 : claim16 := by
  unfold claim16
  decide +kernel

def claim17 : Prop :=
  (35549145643/70000000000:ℚ)-(-37524166103/70000000000:ℚ)=(36536655873/35000000000:ℚ) ∧
  (36536655873/35000000000:ℚ) ≤ (36536655873/35000000000:ℚ) ∧
  0 ≤ (36536655873/70000000000:ℚ) ∧
  (36536655873/70000000000:ℚ) ≤ (38740992679/70000000000:ℚ) ∧
  (36536655873/35000000000:ℚ)=2*(36536655873/70000000000:ℚ)*(1:ℚ)

private theorem check17 : claim17 := by
  unfold claim17
  decide +kernel

def claim18 : Prop :=
  0 < (36536655873/35000000000:ℚ) ∧
  0 < (1:ℚ)

private theorem check18 : claim18 := by
  unfold claim18
  decide +kernel

theorem constraints : ((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ (claim7 ∧ claim8)))) ∧ (((claim9 ∧ claim10) ∧ (claim11 ∧ (claim12 ∧ claim13))) ∧ ((claim14 ∧ claim15) ∧ (claim16 ∧ (claim17 ∧ claim18))))) :=
  ⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, ⟨check7, check8⟩⟩⟩⟩, ⟨⟨⟨check9, check10⟩, ⟨check11, ⟨check12, check13⟩⟩⟩, ⟨⟨check14, check15⟩, ⟨check16, ⟨check17, check18⟩⟩⟩⟩⟩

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
