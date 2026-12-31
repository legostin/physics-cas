-- Arithmetic of scale tests and local bounds. Model translation, enumeration and enclosures are external.
import PhysicsCAS.Dilation

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

def claim0 : Prop :=
  FluxClass.available ⟨4,4,-4,-4,79968⟩ ∧ FluxClass.projects ⟨4,4,-4,-4,79968⟩ (1) (1) (79966)

private theorem check0 : claim0 := by
  unfold claim0
  unfold FluxClass.available FluxClass.projects
  decide +kernel

def claim1 : Prop :=
  FluxClass.lift (1) (1) (79966) (0) (0) = ⟨4,4,-4,-4,79968⟩

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def hess0 : GramFloor.Square 10 ℤ :=
  ![![246919606777,13397138493,-13356124337,39533120,-39640400836,9327892,-19805468063,-21816,-356,-3],
  ![13397138493,2679427943074,-1339639797564,-1339788145510,-2679427943074,1339640041952,-669893950561,1826630,245690854,-4046473],
  ![-13356124337,-1339639797564,4736427978832,14373513366,-1220798590377,-789596377955,-1485341366639,0,0,-17493381906],
  ![39533120,-1339788145510,14373513366,2411312438156,1668398800345,-1003515914300,174326519288,-1826630,-245690854,7560806586],
  ![-39640400836,-2679427943074,-1220798590377,1668398800345,10655790436855,-2665540227185,89581733382,6189817,-245619683,-14447549866],
  ![9327892,1339640041952,-789596377955,-1003515914300,-2665540227185,2139567344824,-1051158223816,-1826630,245690854,2949274260],
  ![-19805468063,-669893950561,-1485341366639,174326519288,89581733382,-1051158223816,4830042054994,2181593,35586,-23315432800],
  ![-21816,1826630,0,-1826630,6189817,-1826630,2181593,247052890840,-4029859986,-30244609],
  ![-356,245690854,0,-245690854,-245619683,245690854,35586,-4029859986,247052890816,4068044348],
  ![-3,-4046473,-17493381906,7560806586,-14447549866,2949274260,-23315432800,-30244609,4068044348,246853519003]]

def factor0 : GramFloor.Square 10 ℤ :=
  ![![214288,0,0,0,0,0,0,0,0,0],
  ![62519,1573060,0,0,0,0,0,0,0,0],
  ![-62328,-849137,1952052,0,0,0,0,0,0,0],
  ![184,-851716,-363125,1163199,0,0,0,0,0,0],
  ![-184987,-1695970,-1369041,-234857,2369562,0,0,0,0,0],
  ![44,851612,-34045,-249783,-559806,914544,0,0,0,0],
  ![-92425,-422181,-947511,-455038,-864114,-1444736,709556,0,0,0],
  ![0,1,0,-1,3,-1,5,214599,0,0],
  ![0,156,68,-76,40,130,448,-18779,213775,0],
  ![0,-3,-8963,3700,-10911,-2774,-61393,-139,19154,203707]]

def claim2 : Prop :=
  ∀ H : GramFloor.Square 10 ℝ, (∀ i j, |H i j - (hess0 i j:ℝ)| ≤ 1) →
    ∀ x, ((201000000000:ℝ) - (1+2543775)*10) * (∑ i, (x i)^2) ≤ GramFloor.form H x

private theorem check2 : claim2 := by
  unfold claim2
  intro H close x
  exact GramFloor.integer H hess0 factor0 201000000000 2543775 (by decide) (by decide +kernel) close x

def claim3 : Prop :=
  (1/5:ℚ) * (1000000000000:ℚ) ≤ (201000000000:ℚ) - 10*(1+(2543775:ℚ)) ∧
  (1/5:ℚ) - (1/10000000000:ℚ)*(72524923:ℚ) = (1927475077/10000000000:ℚ) ∧
  0 < (1927475077/10000000000:ℚ) ∧ 0 < (819033/50000000:ℚ) ∧
  0 ≤ (833342663/100000000000000000000000:ℚ) ∧ 2*(833342663/100000000000000000000000:ℚ) < (1927475077/10000000000:ℚ)*(1/10000000000:ℚ) ∧
  (833342663/100000000000000000000000:ℚ) ≤ (1927475077/10000000000:ℚ)*(86469877/2000000000000000000000:ℚ) ∧
  0 < (117299/2500000:ℚ) ∧
  0 < (12378013/5000000:ℚ) ∧
  0 < (3811819/1000000:ℚ) ∧
  0 < (6772491/5000000:ℚ) ∧
  0 < (56193021/10000000:ℚ) ∧
  0 < (4188221/5000000:ℚ) ∧
  0 < (5125021/10000000:ℚ) ∧
  0 < (3676/78125:ℚ) ∧
  0 < (18683/400000:ℚ) ∧
  0 < (425769/10000000:ℚ)

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  (7018799634874301/100000000000000:ℚ) ≤ (7018799634874303/100000000000000:ℚ) ∧
  0 < (7018799634874301/100000000000000:ℚ)

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  0 < (843155658772871/10000000000000000000000000000:ℚ) ∧
  (843155658772871/10000000000000000000000000000:ℚ) ≤ (105394457346691/1250000000000000000000000000:ℚ) ∧
  0 < (370899920389161:ℚ) ∧
  (370899920389161:ℚ) ≤ (370899920389482039/1000:ℚ) ∧
  0 < (9824588562549557/50000000000000:ℚ) ∧
  (9824588562549557/50000000000000:ℚ) ≤ (9824588562550407/50000000000000:ℚ) ∧
  0 < (9994620912174809/10000000000000000:ℚ) ∧
  (9994620912174809/10000000000000000:ℚ) ≤ (99946209121748177/100000000000000000:ℚ) ∧
  3/4 < (9994620912174809/10000000000000000:ℚ) ∧
  (99946209121748177/100000000000000000:ℚ) < 1 ∧
  0 < (4986266675683333/10000000000000000:ℚ) ∧
  (4986266675683333/10000000000000000:ℚ) ≤ (2493133337841691/5000000000000000:ℚ)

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
