-- Arithmetic of scale tests and local bounds. Model translation, enumeration and enclosures are external.
import PhysicsCAS.Dilation

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

def claim0 : Prop :=
  FluxClass.available ⟨-84,4,20,-4,64456⟩ ∧ FluxClass.projects ⟨-84,4,20,-4,64456⟩ (-101) (1) (64466)

private theorem check0 : claim0 := by
  unfold claim0
  unfold FluxClass.available FluxClass.projects
  decide +kernel

def claim1 : Prop :=
  FluxClass.lift (-101) (1) (64466) (8) (0) = ⟨-84,4,20,-4,64456⟩

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def hess0 : GramFloor.Square 10 ℤ :=
  ![![304284704051,18604556858,-13693582362,-4910967445,-46086776864,-4910970089,-25498872595,-1987224,-29853,17847],
  ![18604556858,3720911713045,-1369358588765,-2351553124280,-3720911713045,1369358930117,-1175776391464,-193033408,375714968,-4834966],
  ![-13693582362,-1369358588765,5754356734757,-265541810587,-1191457633676,-1177197125029,-1750808981231,0,0,-21522856359],
  ![-4910967445,-2351553124280,-265541810587,4405979738209,2298806644601,-974710462258,414340784175,193033408,-375714968,7212778692],
  ![-46086776864,-3720911713045,-1191457633676,2298806644601,13251205082341,-3337203429887,349214641471,204411405,-369744381,-14440277743],
  ![-4910970089,1369358930117,-1177197125029,-974710462258,-3337203429887,3409245708422,-1343532977647,193033408,375714968,-2165795091],
  ![-25498872595,-1175776391464,-1750808981231,414340784175,349214641471,-1343532977647,6304368191324,198722406,2985294,-33541452201],
  ![-1987224,-193033408,0,193033408,204411405,193033408,198722406,304446670213,-4573529103,2734159221],
  ![-29853,375714968,0,-375714968,-369744381,375714968,2985294,-4573529103,304446670179,5321693171],
  ![17847,-4834966,-21522856359,7212778692,-14440277743,-2165795091,-33541452201,2734159221,5321693171,304132069840]]

def factor0 : GramFloor.Square 10 ℤ :=
  ![![321379,0,0,0,0,0,0,0,0,0],
  ![57890,1875249,0,0,0,0,0,0,0,0],
  ![-42609,-728912,2240586,0,0,0,0,0,0,0],
  ![-15281,-1253523,-526604,1534964,0,0,0,0,0,0],
  ![-143403,-1979796,-1178560,-524924,2728644,0,0,0,0,0],
  ![-15281,730700,-287975,-137230,-844445,1363539,0,0,0,0],
  ![-79342,-624548,-986095,-579192,-866674,-1454817,1237557,0,0,0],
  ![-6,-103,-34,30,-9,187,309,321631,0,0],
  ![0,200,65,-59,26,192,371,-14220,321316,0],
  ![0,-3,-9607,1401,-9174,-9156,-51292,8554,17008,316032]]

def claim2 : Prop :=
  ∀ H : GramFloor.Square 10 ℝ, (∀ i j, |H i j - (hess0 i j:ℝ)| ≤ 1) →
    ∀ x, ((201000000000:ℝ) - (1+2880736)*10) * (∑ i, (x i)^2) ≤ GramFloor.form H x

private theorem check2 : claim2 := by
  unfold claim2
  intro H close x
  exact GramFloor.integer H hess0 factor0 201000000000 2880736 (by decide) (by decide +kernel) close x

def claim3 : Prop :=
  (1/5:ℚ) * (1000000000000:ℚ) ≤ (201000000000:ℚ) - 10*(1+(2880736:ℚ)) ∧
  (1/5:ℚ) - (1/10000000000:ℚ)*(89527207:ℚ) = (1910472793/10000000000:ℚ) ∧
  0 < (1910472793/10000000000:ℚ) ∧ 0 < (575783/25000000:ℚ) ∧
  0 ≤ (36674287/100000000000000000000000:ℚ) ∧ 2*(36674287/100000000000000000000000:ℚ) < (1910472793/10000000000:ℚ)*(1/10000000000:ℚ) ∧
  (36674287/100000000000000000000000:ℚ) ≤ (1910472793/10000000000:ℚ)*(9598223/5000000000000000000000:ℚ) ∧
  0 < (1042847/10000000:ℚ) ∧
  0 < (17587963/5000000:ℚ) ∧
  0 < (50213833/10000000:ℚ) ∧
  0 < (23577503/10000000:ℚ) ∧
  0 < (37246847/5000000:ℚ) ∧
  0 < (145357/78125:ℚ) ∧
  0 < (961381/625000:ℚ) ∧
  0 < (208893/2000000:ℚ) ∧
  0 < (1042461/10000000:ℚ) ∧
  0 < (63059/625000:ℚ)

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  (153624419147/25000000000000:ℚ) ≤ (614497676589/100000000000000:ℚ) ∧
  0 < (153624419147/25000000000000:ℚ)

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  0 < (2204093010059063/25000000000000000000000000000:ℚ) ∧
  (2204093010059063/25000000000000000000000000000:ℚ) ≤ (4408186020118279/50000000000000000000000000000:ℚ) ∧
  0 < (174064530800767189/500:ℚ) ∧
  (174064530800767189/500:ℚ) ≤ (174064530800773879/500:ℚ) ∧
  0 < (19284574298929537/100000000000000:ℚ) ∧
  (19284574298929537/100000000000000:ℚ) ≤ (4821143574732403/25000000000000:ℚ) ∧
  0 < (49973424831170653/50000000000000000:ℚ) ∧
  (49973424831170653/50000000000000000:ℚ) ≤ (99946849662341311/100000000000000000:ℚ) ∧
  3/4 < (49973424831170653/50000000000000000:ℚ) ∧
  (99946849662341311/100000000000000000:ℚ) < 1 ∧
  0 < (77917469450001/156250000000000:ℚ) ∧
  (77917469450001/156250000000000:ℚ) ≤ (1246679511200017/2500000000000000:ℚ)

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
