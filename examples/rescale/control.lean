-- Optimal cost over the reals or rational finite-trial arithmetic.
-- Model assembly, full enumeration and interval evaluation are external.
import PhysicsCAS.Rescale

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 48000000
set_option maxRecDepth 24000

def hess0 : GramFloor.Square 10 ℤ :=
  ![![246889437201,13401415156,-13343365462,21152928,-39628113992,-8548055,-19808430696,51151,834,31],
  ![13401415156,2680283275827,-1338296677331,-1341986598497,-2680283275827,1338296921860,-670993176984,9123872,245909562,-4045615],
  ![-13343365462,-1338296677331,4735654517991,13318714552,-1219119304580,-790179728176,-1484540276696,0,0,-17491206917],
  ![21152928,-1341986598497,13318714552,2416491170413,1668944960560,-1002110675904,175159205587,-9123872,-245909562,7553585429],
  ![-39628113992,-2680283275827,-1219119304580,1668944960560,10655602069955,-2665450942563,90762651631,-1106337,-246076390,-14439411490],
  ![-8548055,1338296921860,-790179728176,-1002110675904,-2665450942563,2142237601774,-1051028880980,-9123872,245909562,2932062203],
  ![-19808430696,-670993176984,-1484540276696,175159205587,90762651631,-1051028880980,4830960016475,-5115105,-83414,-23331265555],
  ![51151,9123872,0,-9123872,-1106337,-9123872,-5115105,247022692529,-4028279851,-150949733],
  ![834,245909562,0,-245909562,-246076390,245909562,-83414,-4028279851,247022692504,4068444923],
  ![31,-4045615,-17491206917,7553585429,-14439411490,2932062203,-23331265555,-150949733,4068444923,246823078601]]

def factor0 : GramFloor.Square 10 ℤ :=
  ![![214218,0,0,0,0,0,0,0,0,0],
  ![62560,1573330,0,0,0,0,0,0,0,0],
  ![-62289,-848137,1952290,0,0,0,0,0,0,0],
  ![99,-852963,-363729,1164322,0,0,0,0,0,0],
  ![-184990,-1696218,-1367249,-236323,2370233,0,0,0,0,0],
  ![-40,850616,-35212,-248535,-560918,916543,0,0,0,0],
  ![-92469,-422803,-947039,-455143,-863168,-1442401,716260,0,0,0],
  ![0,6,3,-3,5,-13,-22,214528,0,0],
  ![0,156,68,-76,39,129,440,-18777,213705,0],
  ![0,-3,-8961,3686,-10896,-2811,-60873,-710,19108,203792]]

def claim0 : Prop :=
  ∀ H : GramFloor.Square 10 ℝ, (∀ i j, |H i j - (hess0 i j:ℝ)| ≤ 1) →
    ∀ x, ((201000000000:ℝ) - (1+2403712)*10) * (∑ i, (x i)^2) ≤ GramFloor.form H x

private theorem check0 : claim0 := by
  unfold claim0
  intro H close x
  exact GramFloor.integer H hess0 factor0 201000000000 2403712 (by decide) (by decide +kernel) close x

def claim1 : Prop :=
  (1/5:ℚ) * (1000000000000:ℚ) ≤ (201000000000:ℚ) - 10*(1+(2403712:ℚ)) ∧
  (1/5:ℚ) - (1/10000000000:ℚ)*(72523091:ℚ) = (1927476909/10000000000:ℚ) ∧
  0 < (1927476909/10000000000:ℚ) ∧ 0 < (409641/25000000:ℚ) ∧
  0 ≤ (24890507/20000000000000000000000:ℚ) ∧ 2*(24890507/20000000000000000000000:ℚ) < (1927476909/10000000000:ℚ)*(1/10000000000:ℚ) ∧
  (24890507/20000000000000000000000:ℚ) ≤ (1927476909/10000000000:ℚ)*(64567589/10000000000000000000000:ℚ) ∧
  0 < (234447/5000000:ℚ) ∧
  0 < (2476453/1000000:ℚ) ∧
  0 < (19063731/5000000:ℚ) ∧
  0 < (3392779/2500000:ℚ) ∧
  0 < (56224809/10000000:ℚ) ∧
  0 < (4206531/5000000:ℚ) ∧
  0 < (5220367/10000000:ℚ) ∧
  0 < (235113/5000000:ℚ) ∧
  0 < (466773/10000000:ℚ) ∧
  0 < (426091/10000000:ℚ)

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  (27606512153823/400000000000:ℚ) ≤ (6901628038455751/100000000000000:ℚ) ∧
  0 < (27606512153823/400000000000:ℚ)

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  FluxClass.available ⟨20,4,-20,-4,79920⟩ ∧ FluxClass.projects ⟨20,4,-20,-4,79920⟩ (5) (1) (79910)

private theorem check3 : claim3 := by
  unfold claim3
  unfold FluxClass.available FluxClass.projects
  decide +kernel

def claim4 : Prop :=
  FluxClass.lift (5) (1) (79910) (0) (0) = ⟨20,4,-20,-4,79920⟩

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  FluxClass.available ⟨4,20,-4,-20,15992⟩ ∧ FluxClass.projects ⟨4,20,-4,-20,15992⟩ (1) (5) (15982)

private theorem check5 : claim5 := by
  unfold claim5
  unfold FluxClass.available FluxClass.projects
  decide +kernel

def claim6 : Prop :=
  FluxClass.lift (1) (5) (15982) (0) (0) = ⟨4,20,-4,-20,15992⟩

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  (5:ℤ) = (1)*5 ∧
  (5:ℤ) = 1*5 ∧
  (79910:ℤ) = 15982*5 ∧
  (5:ℕ)^6 = 15625 ∧
  1 / (5:ℚ)^20 = (1/95367431640625:ℚ) ∧
  0 < (563660467716951867/10000000000000000:ℚ) - (32925989271/2500000000000000:ℚ) ∧
  (22546416074598933/200000000000000:ℚ) = 2*(563660467716951867/10000000000000000:ℚ)-(32925989271/2500000000000000:ℚ) ∧
  (1690981073890962891/31250000000000000:ℚ) = (1-1/5)*((1+1/5)*(563660467716951867/10000000000000000:ℚ)-(32925989271/2500000000000000:ℚ)) ∧
  (465777687838394163/31250000000000000:ℚ) = (27606512153823/400000000000:ℚ)-(6605394821011827/122070312500000:ℚ) ∧
  (465777687838394163/5120000:ℚ) = 5^14*(465777687838394163/31250000000000000:ℚ) ∧
  (70457550245124363/625000000000000:ℚ) = 2*(140915116953243351/2500000000000000:ℚ)-(131703957/10000000000000:ℚ) ∧
  (6605394821011827/122070312500000:ℚ) = (1-1/5)*((1+1/5)*(140915116953243351/2500000000000000:ℚ)-(131703957/10000000000000:ℚ)) ∧
  (931555376252918593/62500000000000000:ℚ) = (6901628038455751/100000000000000:ℚ)-(1690981073890962891/31250000000000000:ℚ) ∧
  (931555376252918593/10240000:ℚ) = 5^14*(931555376252918593/62500000000000000:ℚ) ∧
  0 < (465777687838394163/5120000:ℚ)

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
