-- Checks the supplied bounds, weights, interval sums and quadratic extrema.
-- The full calendar, signal compilation and physical hypotheses are external.
import PhysicsCAS.Segment

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxRecDepth 10000

def claim0 : Prop :=
  0 < (6 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  (0:ℚ) = 0

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  ((-1/4:ℚ) + (1/2:ℚ) + (-1/4:ℚ)) = 0

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  ((-1/4:ℚ)*(123403/2:ℚ) + (1/2:ℚ)*(123467/2:ℚ) + (-1/4:ℚ)*(123531/2:ℚ)) = 0

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  ((1/4:ℚ)*(1:ℚ) + (1/2:ℚ)*(1:ℚ) + (1/4:ℚ)*(1:ℚ)) = (1:ℚ) ∧
  (1:ℚ) ≤ 1

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  ((-1/4:ℚ)*(1392562371/625000000:ℚ) + (1/2:ℚ)*(10649295763/5000000000:ℚ) + (-1/4:ℚ)*(1994361973/1000000000:ℚ)) = (186282693/20000000000:ℚ)

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  ((-1/4:ℚ)*(22279063133/10000000000:ℚ) + (1/2:ℚ)*(21300527559/10000000000:ℚ) + (-1/4:ℚ)*(9970846087/5000000000:ℚ)) = (380299811/40000000000:ℚ)

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  ((-1/4:ℚ)*(4253575843/10000000000:ℚ) + (1/2:ℚ)*(58329363/156250000:ℚ) + (-1/4:ℚ)*(3092005841/10000000000:ℚ)) = (6028839/2000000000:ℚ)

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  ((-1/4:ℚ)*(106292881/250000000:ℚ) + (1/2:ℚ)*(1867468451/5000000000:ℚ) + (-1/4:ℚ)*(772538503/2500000000:ℚ)) = (16000569/5000000000:ℚ)

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

def claim9 : Prop :=
  ((-1/4:ℚ)*(706665013/1000000000:ℚ) + (1/2:ℚ)*(7199346863/10000000000:ℚ) + (-1/4:ℚ)*(7333275529/10000000000:ℚ)) = (-1231933/40000000000:ℚ)

private theorem check9 : claim9 := by
  unfold claim9
  decide +kernel

def claim10 : Prop :=
  ((-1/4:ℚ)*(7066649861/10000000000:ℚ) + (1/2:ℚ)*(7199347133/10000000000:ℚ) + (-1/4:ℚ)*(3666637629/5000000000:ℚ)) = (-1230853/40000000000:ℚ)

private theorem check10 : claim10 := by
  unfold claim10
  decide +kernel

def claim11 : Prop :=
  (6028839/2000000000:ℚ) ≤ (186282693/20000000000:ℚ) ∧
  (6028839/2000000000:ℚ) ≤ (6028839/2000000000:ℚ) ∧
  0 ≤ (1:ℚ) ∧
  (1:ℚ) ≤ 1 ∧
  ((1-(1:ℚ))*(186282693/20000000000:ℚ)+(1:ℚ)*(6028839/2000000000:ℚ)+(1:ℚ)*(1-(1:ℚ))*(1230853/40000000000:ℚ)) = (6028839/2000000000:ℚ) ∧
  0 ≤ (1230853/40000000000:ℚ)

private theorem check11 : claim11 := by
  unfold claim11
  decide +kernel

def claim12 : Prop :=
  (-380299811/40000000000:ℚ) ≤ (-380299811/40000000000:ℚ) ∧
  (-380299811/40000000000:ℚ) ≤ (-16000569/5000000000:ℚ) ∧
  0 ≤ (0:ℚ) ∧
  (0:ℚ) ≤ 1 ∧
  ((1-(0:ℚ))*(-380299811/40000000000:ℚ)+(0:ℚ)*(-16000569/5000000000:ℚ)+(0:ℚ)*(1-(0:ℚ))*(-1231933/40000000000:ℚ)) = (-380299811/40000000000:ℚ) ∧
  0 ≤ (-16000569/5000000000:ℚ)-(-380299811/40000000000:ℚ)+(-1231933/40000000000:ℚ)

private theorem check12 : claim12 := by
  unfold claim12
  decide +kernel

def claim13 : Prop :=
  ((-1/4:ℚ)*(7456207457/2500000000:ℚ) + (1/2:ℚ)*(13986202909/5000000000:ℚ) + (-1/4:ℚ)*(26710588481/10000000000:ℚ)) = (-590606673/40000000000:ℚ)

private theorem check13 : claim13 := by
  unfold claim13
  decide +kernel

def claim14 : Prop :=
  ((-1/4:ℚ)*(14911128781/5000000000:ℚ) + (1/2:ℚ)*(1118998677/400000000:ℚ) + (-1/4:ℚ)*(13354012881/5000000000:ℚ)) = (-290174737/20000000000:ℚ)

private theorem check14 : claim14 := by
  unfold claim14
  decide +kernel

def claim15 : Prop :=
  ((-1/4:ℚ)*(9004033/15625000:ℚ) + (1/2:ℚ)*(2418610829/5000000000:ℚ) + (-1/4:ℚ)*(2102228631/5000000000:ℚ)) = (-146297533/20000000000:ℚ)

private theorem check15 : claim15 := by
  unfold claim15
  decide +kernel

def claim16 : Prop :=
  ((-1/4:ℚ)*(5760111831/10000000000:ℚ) + (1/2:ℚ)*(2419841629/5000000000:ℚ) + (-1/4:ℚ)*(2100999773/5000000000:ℚ)) = (-282744861/40000000000:ℚ)

private theorem check16 : claim16 := by
  unfold claim16
  decide +kernel

def claim17 : Prop :=
  ((-1/4:ℚ)*(585682953/625000000:ℚ) + (1/2:ℚ)*(9546893429/10000000000:ℚ) + (-1/4:ℚ)*(151945207/156250000:ℚ)) = (-816819/20000000000:ℚ)

private theorem check17 : claim17 := by
  unfold claim17
  decide +kernel

def claim18 : Prop :=
  ((-1/4:ℚ)*(2342731723/2500000000:ℚ) + (1/2:ℚ)*(9546893787/10000000000:ℚ) + (-1/4:ℚ)*(9724492889/10000000000:ℚ)) = (-1632207/40000000000:ℚ)

private theorem check18 : claim18 := by
  unfold claim18
  decide +kernel

def claim19 : Prop :=
  (-590606673/40000000000:ℚ) ≤ (-590606673/40000000000:ℚ) ∧
  (-590606673/40000000000:ℚ) ≤ (-146297533/20000000000:ℚ) ∧
  0 ≤ (0:ℚ) ∧
  (0:ℚ) ≤ 1 ∧
  ((1-(0:ℚ))*(-590606673/40000000000:ℚ)+(0:ℚ)*(-146297533/20000000000:ℚ)+(0:ℚ)*(1-(0:ℚ))*(1632207/40000000000:ℚ)) = (-590606673/40000000000:ℚ) ∧
  0 ≤ (1632207/40000000000:ℚ)

private theorem check19 : claim19 := by
  unfold claim19
  decide +kernel

def claim20 : Prop :=
  (282744861/40000000000:ℚ) ≤ (290174737/20000000000:ℚ) ∧
  (282744861/40000000000:ℚ) ≤ (282744861/40000000000:ℚ) ∧
  0 ≤ (1:ℚ) ∧
  (1:ℚ) ≤ 1 ∧
  ((1-(1:ℚ))*(290174737/20000000000:ℚ)+(1:ℚ)*(282744861/40000000000:ℚ)+(1:ℚ)*(1-(1:ℚ))*(-816819/20000000000:ℚ)) = (282744861/40000000000:ℚ) ∧
  (282744861/40000000000:ℚ)-(290174737/20000000000:ℚ)-(-816819/20000000000:ℚ) ≤ 0

private theorem check20 : claim20 := by
  unfold claim20
  decide +kernel

def claim21 : Prop :=
  (6028839/2000000000:ℚ)-(-282744861/40000000000:ℚ)=(403321641/40000000000:ℚ) ∧
  (403321641/40000000000:ℚ) ≤ (403321641/40000000000:ℚ) ∧
  0 ≤ (403321641/80000000000:ℚ) ∧
  (403321641/80000000000:ℚ) ≤ (420641209/80000000000:ℚ) ∧
  (403321641/40000000000:ℚ)=2*(403321641/80000000000:ℚ)*(1:ℚ)

private theorem check21 : claim21 := by
  unfold claim21
  decide +kernel

def claim22 : Prop :=
  0 < (403321641/40000000000:ℚ) ∧
  0 < (1:ℚ)

private theorem check22 : claim22 := by
  unfold claim22
  decide +kernel

def claim23 : Prop :=
  (-7768214891/1000000000:ℚ) ≤ (-64937147137/20000000000:ℚ) ∧
  (-19420537233/2500000000:ℚ) ≤ (-7768214891/1000000000:ℚ) ∧
  (-64937147137/20000000000:ℚ) ≤ (-64937147137/20000000000:ℚ) ∧
  (-7768214891/1000000000:ℚ) ≤ (-7768214891/1000000000:ℚ) ∧
  (-64937147137/20000000000:ℚ) ≤ (-16234286769/5000000000:ℚ)

private theorem check23 : claim23 := by
  unfold claim23
  decide +kernel

theorem constraints : ((((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ (claim9 ∧ (claim10 ∧ claim11)))) ∧ (((claim12 ∧ (claim13 ∧ claim14)) ∧ (claim15 ∧ (claim16 ∧ claim17))) ∧ ((claim18 ∧ (claim19 ∧ claim20)) ∧ (claim21 ∧ (claim22 ∧ claim23))))) :=
  ⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨check9, ⟨check10, check11⟩⟩⟩⟩, ⟨⟨⟨check12, ⟨check13, check14⟩⟩, ⟨check15, ⟨check16, check17⟩⟩⟩, ⟨⟨check18, ⟨check19, check20⟩⟩, ⟨check21, ⟨check22, check23⟩⟩⟩⟩⟩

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
