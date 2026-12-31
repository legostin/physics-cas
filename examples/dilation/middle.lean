-- Arithmetic of scale tests and local bounds. Model translation, enumeration and enclosures are external.
import PhysicsCAS.Dilation

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

def claim0 : Prop :=
  FluxClass.available ⟨-4,4,4,-4,79856⟩ ∧ FluxClass.projects ⟨-4,4,4,-4,79856⟩ (-1) (1) (79858)

private theorem check0 : claim0 := by
  unfold claim0
  unfold FluxClass.available FluxClass.projects
  decide +kernel

def claim1 : Prop :=
  FluxClass.lift (-1) (1) (79858) (0) (0) = ⟨-4,4,4,-4,79856⟩

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def hess0 : GramFloor.Square 10 ℤ :=
  ![![287783794822,15930407398,-15928556299,36944,-47854552277,-671072,-23927375670,-71779,-1195,9],
  ![15930407398,3186081785124,-1592950032039,-1593131753084,-3186081785124,1592950337604,-796565723760,-2238030,296590366,-4933982],
  ![-15928556299,-1592950032039,5685926375159,28182292339,-1446789098015,-923861949141,-1752490032544,0,0,-20707116125],
  ![36944,-1593131753084,28182292339,2903417134308,2014048402640,-1190603187801,225801838638,2238030,-296590366,9003878764],
  ![-47854552277,-3186081785124,-1446789098015,2014048402640,12829662233072,-3172953886091,138131985768,12117780,-296351358,-17526056082],
  ![-671072,1592950337604,-923861949141,-1190603187801,-3172953886091,2549789730202,-1245241703726,2238030,296590366,3659346017],
  ![-23927375670,-796565723760,-1752490032544,225801838638,138131985768,-1245241703726,5822916621212,7177905,119504,-27907790937],
  ![-71779,-2238030,0,2238030,12117780,2238030,7177905,287943468493,-4793924607,36137639],
  ![-1195,296590366,0,-296590366,-296351358,296590366,119504,-4793924607,287943468463,4789075965],
  ![9,-4933982,-20707116125,9003878764,-17526056082,3659346017,-27907790937,36137639,4789075965,287705579396]]

def factor0 : GramFloor.Square 10 ℤ :=
  ![![294590,0,0,0,0,0,0,0,0,0],
  ![54077,1726892,0,0,0,0,0,0,0,0],
  ![-54070,-920744,2152726,0,0,0,0,0,0,0],
  ![0,-922543,-381490,1306061,0,0,0,0,0,0],
  ![-162445,-1839893,-1463095,-184898,2653720,0,0,0,0,0],
  ![-2,922438,-34623,-270143,-594024,1034822,0,0,0,0],
  ![-81223,-458728,-1012322,-446828,-860232,-1438749,1170657,0,0,0],
  ![0,-1,0,1,4,6,16,294861,0,0],
  ![0,172,74,-84,43,139,302,-16258,294412,0],
  ![0,-3,-9620,4082,-11626,-2391,-42083,125,16323,290547]]

def claim2 : Prop :=
  ∀ H : GramFloor.Square 10 ℝ, (∀ i j, |H i j - (hess0 i j:ℝ)| ≤ 1) →
    ∀ x, ((201000000000:ℝ) - (1+4065647)*10) * (∑ i, (x i)^2) ≤ GramFloor.form H x

private theorem check2 : claim2 := by
  unfold claim2
  intro H close x
  exact GramFloor.integer H hess0 factor0 201000000000 4065647 (by decide) (by decide +kernel) close x

def claim3 : Prop :=
  (1/5:ℚ) * (1000000000000:ℚ) ≤ (201000000000:ℚ) - 10*(1+(4065647:ℚ)) ∧
  (1/5:ℚ) - (1/10000000000:ℚ)*(84537568:ℚ) = (59858201/312500000:ℚ) ∧
  0 < (59858201/312500000:ℚ) ∧ 0 < (1951897/100000000:ℚ) ∧
  0 ≤ (1314987/10000000000000000000000:ℚ) ∧ 2*(1314987/10000000000000000000000:ℚ) < (59858201/312500000:ℚ)*(1/10000000000:ℚ) ∧
  (1314987/10000000000000000000000:ℚ) ≤ (59858201/312500000:ℚ)*(1716279/2500000000000000000000:ℚ) ∧
  0 < (877837/10000000:ℚ) ∧
  0 < (7457977/2500000:ℚ) ∧
  0 < (11588811/2500000:ℚ) ∧
  0 < (17072311/10000000:ℚ) ∧
  0 < (35231051/5000000:ℚ) ∧
  0 < (428817/400000:ℚ) ∧
  0 < (215169/156250:ℚ) ∧
  0 < (439717/5000000:ℚ) ∧
  0 < (876819/10000000:ℚ) ∧
  0 < (854313/10000000:ℚ)

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  (164521881051091/100000000000000:ℚ) ≤ (41130470262773/25000000000000:ℚ) ∧
  0 < (164521881051091/100000000000000:ℚ)

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  0 < (569910826825933/6250000000000000000000000000:ℚ) ∧
  (569910826825933/6250000000000000000000000000:ℚ) ≤ (4559286614607521/50000000000000000000000000000:ℚ) ∧
  0 < (85031923365776649/250:ℚ) ∧
  (85031923365776649/250:ℚ) ≤ (42515961682888909/125:ℚ) ∧
  0 < (3897433808683609/20000000000000:ℚ) ∧
  (3897433808683609/20000000000000:ℚ) ≤ (19487169043418073/100000000000000:ℚ) ∧
  0 < (99944587670242763/100000000000000000:ℚ) ∧
  (99944587670242763/100000000000000000:ℚ) ≤ (49972293835121383/50000000000000000:ℚ) ∧
  3/4 < (99944587670242763/100000000000000000:ℚ) ∧
  (49972293835121383/50000000000000000:ℚ) < 1 ∧
  0 < (2493073599151083/5000000000000000:ℚ) ∧
  (2493073599151083/5000000000000000:ℚ) ≤ (623268399787771/1250000000000000:ℚ)

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

theorem constraints : ((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) :=
  ⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms PowerTest.necessary
#print axioms PowerTest.diff
#print axioms PowerTest.first
#print axioms PowerTest.eliminate
#print axioms PowerTest.extra
#print axioms GaugeCeiling.poly
#print axioms GaugeCeiling.slope
#print axioms GaugeCeiling.paid
#print axioms GaugeCeiling.below
#print axioms GaugeCeiling.balance
#print axioms GaugeCeiling.compactify
#print axioms GaugeCeiling.cancellation
#print axioms GaugeCeiling.ceiling
#print axioms GaugeCeiling.atMinimum
#print axioms GaugeCeiling.large
#print axioms GaugeCeiling.twenty
#print axioms ScaleOrbit.recover
#print axioms ScaleOrbit.volume
#print axioms ScaleOrbit.transform
#print axioms ScaleOrbit.restriction
#print axioms ScaleOrbit.radial
#print axioms ScaleOrbit.fourPowers
#print axioms ScaleStability.linear
#print axioms ScaleStability.quadratic
#print axioms ScaleStability.strict
#print axioms ScaleStability.sharp
#print axioms Dilation.domain
#print axioms Dilation.base
#print axioms Dilation.other
#print axioms Dilation.radialSlope
#print axioms Dilation.balances
#print axioms Dilation.critical
#print axioms Dilation.pullback
#print axioms Dilation.stationary
#print axioms Dilation.test
#print axioms Dilation.stability
#print axioms Dilation.stable
#print axioms Dilation.strip
#print axioms Dilation.sensitivity
#print axioms Dilation.winding
#print axioms Dilation.floorRatio
#print axioms Minimum.growth
#print axioms Minimum.interval
#print axioms Minimum.isolate
#print axioms Minimum.transverse
#print axioms GramFloor.sum_eq
#print axioms GramFloor.gram
#print axioms GramFloor.small
#print axioms GramFloor.floor
#print axioms GramFloor.integer
