-- The main negative-coupling cases include the exact exponential theorem.
-- Mask recognition, root reduction and the other sign tests are external.
import PhysicsCAS.Polygon

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

def claim0 : Prop :=
  2≤6*1 ∧ 6*1≤62

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  6*1=2*3 ∧
  3≤3 ∧ 3%2=1

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  6=2*3*1

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  1<3 ∧ 3 ∣ 3

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  0<(1/10000:ℚ) ∧ (1/10000:ℚ)≤1 ∧
  0<(3/16:ℚ) ∧ 0<(1/1280:ℚ) ∧
  (361/3201186852864000:ℚ)*121645100408832000=2*19^3 ∧
  2*400*(1/10000:ℚ) ≤ 19^3 ∧
  0<(99999999999999166666666369047619/100000000000000000000000000000000:ℚ) ∧ (99999999999999166666666369047619/100000000000000000000000000000000:ℚ)≤1 ∧
  (99999999999999166666666369047619/100000000000000000000000000000000:ℚ)*(3/16:ℚ)≤(3/16:ℚ)-(1/10000:ℚ)^3*(1562500000558035714372907366079648794493077310917912546079835671879928363459441665222434320196882011731408280151234123/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℚ)

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  (3/16:ℚ)*2^4*6=18

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  (3/256:ℚ)*2^6*120=90

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  (1/1280:ℚ)*2^7*720=72

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  (3/10240:ℚ)*2^8*5040=378

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

def claim9 : Prop :=
  (1/35840:ℚ)*2^9*40320=576

private theorem check9 : claim9 := by
  unfold claim9
  decide +kernel

def claim10 : Prop :=
  (31/6881280:ℚ)*2^10*362880=1674

private theorem check10 : claim10 := by
  unfold claim10
  decide +kernel

def claim11 : Prop :=
  (1/2293760:ℚ)*2^11*3628800=3240

private theorem check11 : claim11 := by
  unfold claim11
  decide +kernel

def claim12 : Prop :=
  (13/275251200:ℚ)*2^12*39916800=7722

private theorem check12 : claim12 := by
  unfold claim12
  decide +kernel

def claim13 : Prop :=
  (1/243302400:ℚ)*2^13*479001600=16128

private theorem check13 : claim13 := by
  unfold claim13
  decide +kernel

def claim14 : Prop :=
  (17/48444211200:ℚ)*2^14*6227020800=35802

private theorem check14 : claim14 := by
  unfold claim14
  decide +kernel

def claim15 : Prop :=
  (151/5667972710400:ℚ)*2^15*87178291200=76104

private theorem check15 : claim15 := by
  unfold claim15
  decide +kernel

def claim16 : Prop :=
  (73/38088776613888:ℚ)*2^16*1307674368000=164250

private theorem check16 : claim16 := by
  unfold claim16
  decide +kernel

def claim17 : Prop :=
  (101/793516179456000:ℚ)*2^17*20922789888000=349056

private theorem check17 : claim17 := by
  unfold claim17
  decide +kernel

def claim18 : Prop :=
  (347/43530030415872000:ℚ)*2^18*355687428096000=743274

private theorem check18 : claim18 := by
  unfold claim18
  decide +kernel

def claim19 : Prop :=
  (7279/15540220858466304000:ℚ)*2^19*6402373705728000=1572264

private theorem check19 : claim19 := by
  unfold claim19
  decide +kernel

def claim20 : Prop :=
  (3/16:ℚ)*1*(1/10000:ℚ)^0+(3/256:ℚ)*3*(1/10000:ℚ)^2+(3/10240:ℚ)*5*(1/10000:ℚ)^4+(31/6881280:ℚ)*7*(1/10000:ℚ)^6+(13/275251200:ℚ)*9*(1/10000:ℚ)^8+(17/48444211200:ℚ)*11*(1/10000:ℚ)^10+(73/38088776613888:ℚ)*13*(1/10000:ℚ)^12+(347/43530030415872000:ℚ)*15*(1/10000:ℚ)^14+(361/3201186852864000:ℚ)*(1/10000:ℚ)^16 ≤ (23437500043945312518310546878941853841677166166807923998154621130930057614463969185691981632430535757298561185548079071/125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℚ) ∧
  2*(1/1280:ℚ)*(1/10000:ℚ)^0+2*(1/35840:ℚ)*(1/10000:ℚ)^2+2*(1/2293760:ℚ)*(1/10000:ℚ)^4+2*(1/243302400:ℚ)*(1/10000:ℚ)^6+2*(151/5667972710400:ℚ)*(1/10000:ℚ)^8+2*(101/793516179456000:ℚ)*(1/10000:ℚ)^10+2*(7279/15540220858466304000:ℚ)*(1/10000:ℚ)^12+(361/3201186852864000:ℚ)*(1/10000:ℚ)^13 ≤ (1562500000558035714372907366079648794493077310917912546079835671879928363459441665222434320196882011731408280151234123/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℚ) ∧
  0<(3/16:ℚ) ∧ (3/16:ℚ) ≤ (3/16:ℚ)*((99999999999999166666666369047619/100000000000000000000000000000000:ℚ)^0) ∧
  0<(312499999999994791666664806612722916713169281183072233888284026770272038237443209574578127460567858295834000674393517/200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℚ) ∧ (312499999999994791666664806612722916713169281183072233888284026770272038237443209574578127460567858295834000674393517/200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℚ) ≤ (1/1280:ℚ)*(1+(99999999999999166666666369047619/100000000000000000000000000000000:ℚ)^4) ∧
  (1562499999999973958333324033063614583565846405915361169441420133851360191187216047872890637302839291479170003371967585/187500000351562500146484375031534830733417329334463391985236969047440460915711753485535853059444286058388489484384632568:ℚ)*(23437500043945312518310546878941853841677166166807923998154621130930057614463969185691981632430535757298561185548079071/125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℚ)=(312499999999994791666664806612722916713169281183072233888284026770272038237443209574578127460567858295834000674393517/200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℚ) ∧ (1562500000558035714372907366079648794493077310917912546079835671879928363459441665222434320196882011731408280151234123/187500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℚ)*(3/16:ℚ)=(1562500000558035714372907366079648794493077310917912546079835671879928363459441665222434320196882011731408280151234123/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℚ) ∧
  (1/120:ℚ)*(3/16:ℚ)*1=2*(1/1280:ℚ)

private theorem check20 : claim20 := by
  unfold claim20
  decide +kernel

def claim21 : Prop :=
  (-7:ℚ)≤(-5:ℚ)

private theorem check21 : claim21 := by
  unfold claim21
  decide +kernel

def claim22 : Prop :=
  0<(15/4:ℚ)

private theorem check22 : claim22 := by
  unfold claim22
  decide +kernel

def claim23 : Prop :=
  Polygon.Guaranteed 3 (5:ℚ) (15/4:ℚ)

private theorem check23 : claim23 := by
  unfold claim23
  apply Polygon.uniform
  decide +kernel

theorem constraints : ((((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ (claim9 ∧ (claim10 ∧ claim11)))) ∧ (((claim12 ∧ (claim13 ∧ claim14)) ∧ (claim15 ∧ (claim16 ∧ claim17))) ∧ ((claim18 ∧ (claim19 ∧ claim20)) ∧ (claim21 ∧ (claim22 ∧ claim23))))) :=
  ⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨check9, ⟨check10, check11⟩⟩⟩⟩, ⟨⟨⟨check12, ⟨check13, check14⟩⟩, ⟨check15, ⟨check16, check17⟩⟩⟩, ⟨⟨check18, ⟨check19, check20⟩⟩, ⟨check21, ⟨check22, check23⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Polygon.mean
#print axioms Polygon.pure
#print axioms Polygon.half
#print axioms Polygon.walk
#print axioms Polygon.walk_nonneg
#print axioms Polygon.below
#print axioms Polygon.path
#print axioms Polygon.leading
#print axioms Polygon.node
#print axioms Polygon.series_node
#print axioms Polygon.series
#print axioms Polygon.step_sign
#print axioms Polygon.response_bound
#print axioms Polygon.partialA
#print axioms Polygon.partialB
#print axioms Polygon.first_paired
#print axioms Polygon.mixed_paired
#print axioms Polygon.unchanged
#print axioms Polygon.mixing
#print axioms Polygon.tangent
#print axioms Polygon.rotation
#print axioms Polygon.invariant
#print axioms Polygon.rotation_angle
#print axioms Polygon.prime_counts
#print axioms Polygon.prime_moment
#print axioms Polygon.increase
#print axioms Polygon.uniform
#print axioms Polygon.window
#print axioms Polygon.conic
#print axioms Polygon.quadratic
#print axioms Polygon.generators
