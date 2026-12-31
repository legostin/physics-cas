-- Optimal cost over the reals or rational finite-trial arithmetic.
-- Model assembly, full enumeration and interval evaluation are external.
import PhysicsCAS.Rescale

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 48000000
set_option maxRecDepth 24000

def hess0 : GramFloor.Square 10 ℤ :=
  ![![277088813149,15269711228,-15237003913,-10280905,-45670776012,-18690809,-22841930109,59410,984,37],
  ![15269711228,3053942534990,-1524821711820,-1529120823170,-3053942534990,1524822001191,-764560266900,10632788,283401996,-4697660],
  ![-15237003913,-1524821711820,5434704256237,23160343081,-1385551126113,-889469948684,-1681569543188,0,0,-19861546012],
  ![-10280905,-1529120823170,23160343081,2779581563414,1923393767258,-1139844406544,212962626174,-10632788,-283401996,8616136531],
  ![-45670776012,-3053942534990,-1385551126113,1923393767258,12255835983882,-3039502621111,126274861937,-1249234,-283598774,-16702765649],
  ![-18690809,1524822001191,-889469948684,-1139844406544,-3039502621111,2445043508861,-1194168033381,-10632788,283401996,3450580487],
  ![-22841930109,-764560266900,-1681569543188,212962626174,126274861937,-1194168033381,5561867838333,-5941011,-98389,-26716947361],
  ![59410,10632788,0,-10632788,-1249234,-10632788,-5941011,277241500650,-4591383120,-172613044],
  ![984,283401996,0,-283401996,-283598774,283401996,-98389,-4591383120,277241500621,4600756041],
  ![37,-4697660,-19861546012,8616136531,-16702765649,3450580487,-26716947361,-172613044,4600756041,277013459382]]

def factor0 : GramFloor.Square 10 ℤ :=
  ![![275842,0,0,0,0,0,0,0,0,0],
  ![55357,1688158,0,0,0,0,0,0,0,0],
  ![-55238,-901435,2101920,0,0,0,0,0,0,0],
  ![-37,-905791,-377442,1271086,0,0,0,0,0,0],
  ![-165569,-1803609,-1437035,-198808,2582600,0,0,0,0,0],
  ![-68,903248,-35803,-263715,-586342,1006758,0,0,0,0],
  ![-82808,-450181,-995258,-448799,-859146,-1435589,1077191,0,0,0],
  ![0,6,3,-3,5,-14,-16,276118,0,0],
  ![0,168,72,-82,41,136,316,-16628,275617,0],
  ![0,-3,-9451,3970,-11423,-2519,-44350,-627,16712,271154]]

def claim0 : Prop :=
  ∀ H : GramFloor.Square 10 ℝ, (∀ i j, |H i j - (hess0 i j:ℝ)| ≤ 1) →
    ∀ x, ((201000000000:ℝ) - (1+2143604)*10) * (∑ i, (x i)^2) ≤ GramFloor.form H x

private theorem check0 : claim0 := by
  unfold claim0
  intro H close x
  exact GramFloor.integer H hess0 factor0 201000000000 2143604 (by decide) (by decide +kernel) close x

def claim1 : Prop :=
  (1/5:ℚ) * (1000000000000:ℚ) ≤ (201000000000:ℚ) - 10*(1+(2143604:ℚ)) ∧
  (1/5:ℚ) - (1/10000000000:ℚ)*(81401516:ℚ) = (479649621/2500000000:ℚ) ∧
  0 < (479649621/2500000000:ℚ) ∧ 0 < (1869931/100000000:ℚ) ∧
  0 ≤ (1982738627/100000000000000000000000:ℚ) ∧ 2*(1982738627/100000000000000000000000:ℚ) < (479649621/2500000000:ℚ)*(1/10000000000:ℚ) ∧
  (1982738627/100000000000000000000000:ℚ) ≤ (479649621/2500000000:ℚ)*(129178841/1250000000000000000000:ℚ) ∧
  0 < (96361/1250000:ℚ) ∧
  0 < (28509179/10000000:ℚ) ∧
  0 < (353549/80000:ℚ) ∧
  0 < (2021377/1250000:ℚ) ∧
  0 < (66738891/10000000:ℚ) ∧
  0 < (5073787/5000000:ℚ) ∧
  0 < (1459241/1250000:ℚ) ∧
  0 < (154483/2000000:ℚ) ∧
  0 < (192421/2500000:ℚ) ∧
  0 < (186357/2500000:ℚ)

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  (977106148391247/50000000000000:ℚ) ≤ (390842459356499/20000000000000:ℚ) ∧
  0 < (977106148391247/50000000000000:ℚ)

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  FluxClass.available ⟨20,4,-20,-4,79840⟩ ∧ FluxClass.projects ⟨20,4,-20,-4,79840⟩ (5) (1) (79830)

private theorem check3 : claim3 := by
  unfold claim3
  unfold FluxClass.available FluxClass.projects
  decide +kernel

def claim4 : Prop :=
  FluxClass.lift (5) (1) (79830) (0) (0) = ⟨20,4,-20,-4,79840⟩

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  FluxClass.available ⟨4,20,-4,-20,15976⟩ ∧ FluxClass.projects ⟨4,20,-4,-20,15976⟩ (1) (5) (15966)

private theorem check5 : claim5 := by
  unfold claim5
  unfold FluxClass.available FluxClass.projects
  decide +kernel

def claim6 : Prop :=
  FluxClass.lift (1) (5) (15966) (0) (0) = ⟨4,20,-4,-20,15976⟩

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  (5:ℤ) = (1)*5 ∧
  (5:ℤ) = 1*5 ∧
  (79830:ℤ) = 15966*5 ∧
  (5:ℕ)^6 = 15625 ∧
  1 / (5:ℚ)^20 = (1/95367431640625:ℚ) ∧
  0 < (329524113644207419/5000000000000000:ℚ) - (79418421633/5000000000000000:ℚ) ∧
  (131809629573998641/1000000000000000:ℚ) = 2*(329524113644207419/5000000000000000:ℚ)-(79418421633/5000000000000000:ℚ) ∧
  (1977144284773136349/31250000000000000:ℚ) = (1-1/5)*((1+1/5)*(329524113644207419/5000000000000000:ℚ)-(79418421633/5000000000000000:ℚ)) ∧
  (-273290589464084873/6250000000000000:ℚ) = (977106148391247/50000000000000:ℚ)-(98857214503247687/1562500000000000:ℚ) ∧
  (-273290589464084873/1024000:ℚ) = 5^14*(-273290589464084873/6250000000000000:ℚ) ∧
  (41190509352120739/312500000000000:ℚ) = 2*(65904822905235269/1000000000000000:ℚ)-(39709210433/2500000000000000:ℚ) ∧
  (98857214503247687/1562500000000000:ℚ) = (1-1/5)*((1+1/5)*(65904822905235269/1000000000000000:ℚ)-(39709210433/2500000000000000:ℚ)) ∧
  (-2732905884057213323/62500000000000000:ℚ) = (390842459356499/20000000000000:ℚ)-(1977144284773136349/31250000000000000:ℚ) ∧
  (-2732905884057213323/10240000:ℚ) = 5^14*(-2732905884057213323/62500000000000000:ℚ) ∧
  (-2732905884057213323/10240000:ℚ) < 0

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

theorem constraints : (((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ claim7))) :=
  ⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, check7⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms FluxBalance.agree
#print axioms FluxBalance.recover
#print axioms FluxBalance.valid
#print axioms FluxBalance.fixed
#print axioms FluxBalance.balanced
#print axioms FluxBalance.budget
#print axioms FluxBalance.costs
#print axioms FluxBalance.second
#print axioms FluxBalance.wall
#print axioms FluxBalance.mixed
#print axioms FluxBalance.split
#print axioms FluxBalance.defect
#print axioms FluxBalance.bound
#print axioms FluxBalance.strict
#print axioms FluxBalance.zero
#print axioms FluxBalance.radialCost
#print axioms FluxBalance.pressure
#print axioms FluxBalance.signs
#print axioms FluxPath.envelope
#print axioms FluxPath.physical
#print axioms FluxPath.partialSlope
#print axioms FluxPath.response
#print axioms FluxPath.inverse
#print axioms FluxPath.growth
#print axioms FluxPath.falling
#print axioms FluxPath.noReturn
#print axioms FluxPath.rising
#print axioms FluxPath.retune
#print axioms FluxSharp.sufficient
#print axioms FluxSharp.exampleState
#print axioms FluxSharp.unique
#print axioms FluxTrial.commute
#print axioms FluxTrial.volume
#print axioms FluxTrial.gauge
#print axioms FluxTrial.scale
#print axioms FluxTrial.exactTrial
#print axioms FluxTrial.factor
#print axioms Rescale.coefficient
#print axioms Rescale.positive
#print axioms Rescale.finite
#print axioms Rescale.drop
#print axioms Rescale.negative
#print axioms Rescale.robust
#print axioms Rescale.boundary
#print axioms MonotoneBranch.compare
#print axioms MonotoneBranch.scaleSlope
#print axioms MonotoneBranch.scaled
#print axioms Minimum.growth
#print axioms Minimum.interval
#print axioms Minimum.isolate
#print axioms Minimum.transverse
#print axioms GramFloor.sum_eq
#print axioms GramFloor.gram
#print axioms GramFloor.small
#print axioms GramFloor.floor
#print axioms GramFloor.integer
#print axioms FluxClass.realizes
#print axioms FluxClass.inverse
#print axioms FluxClass.full
