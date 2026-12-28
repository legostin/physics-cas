-- Real scalar consequences for a compiled test. Data, trigonometric intervals,
-- subdivision and checking the individual integer matrices remain external.
import PhysicsCAS.Mixing

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (5267742211/418366620000 : ℝ) * (467/10 : ℝ) * (126/5 : ℝ) = 2 * (5267742211/711000000 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  ∀ d : ℝ, (12849323/46700000 : ℝ) ≤ d + (330284664844933614155623994273163681276501180215562591/1538697742405138204233814091235599209594726562500000000 : ℝ) → (4566397/25200000 : ℝ) ≤ (330284664844933614155623994273163681276501180215562591/1538697742405138204233814091235599209594726562500000000 : ℝ) - d → False

private theorem check1 : claim1 := by
  unfold claim1
  intro d hp hq
  linarith only [hp,hq]

def claim2 : Prop :=
  ∀ d : ℝ, (12849323/46700000 : ℝ) ≤ d + (330284664844933614155623994273163681276501180215562591/1538697742405138204233814091235599209594726562500000000 : ℝ) → (4566397/25200000 : ℝ) ≤ (330284664844933614155623994273163681276501180215562591/1538697742405138204233814091235599209594726562500000000 : ℝ) - d → False

private theorem check2 : claim2 := by
  unfold claim2
  intro d hp hq
  linarith only [hp,hq]

def claim3 : Prop :=
  (1+(2577424279532359307005625821875396008598228292650899309634377911524346354898627455019/82250046945837916832543193139858836930004216781426067020900250000000000000000000000 : ℝ)^2)*(110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ) ≤ 2*(2577424279532359307005625821875396008598228292650899309634377911524346354898627455019/82250046945837916832543193139858836930004216781426067020900250000000000000000000000 : ℝ)*(5267742211/418366620000 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  (2446170799007789579840090207585618514454086865971510439593750000000000000000000000000000000000000/834417930981250952356713209520817018853663867626451733041480761040005805245971747271957224922243543697 : ℝ)*(157079632679489661923/25000000000000000000 : ℝ)^2*((5267742211/711000000 : ℝ)-(110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ)*(467/10 : ℝ)*(126/5 : ℝ)/2) = (110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  ∀ u v : ℝ, 1/(6000 : ℝ) ≤ u → (2577424279532359307005625821875396008598228292650899309634377911524346354898627455019/82250046945837916832543193139858836930004216781426067020900250000000000000000000000 : ℝ)*u ≤ v → u*v ≤ (2446170799007789579840090207585618514454086865971510439593750000000000000000000000000000000000000/834417930981250952356713209520817018853663867626451733041480761040005805245971747271957224922243543697 : ℝ) →
    (1/6000 : ℝ) ≤ u ∧ u ≤ (1/3000 : ℝ) ∧ (31/6000 : ℝ) ≤ v ∧ v ≤ (53/3000 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  intro u v h1 h2 h3
  have h := MixingLaw.box (T := (6000 : ℝ)) (by norm_num) h1 (by norm_num) h2 h3
  have h4 : (2577424279532359307005625821875396008598228292650899309634377911524346354898627455019/82250046945837916832543193139858836930004216781426067020900250000000000000000000000 : ℝ)*u^2 ≤ (2577424279532359307005625821875396008598228292650899309634377911524346354898627455019/82250046945837916832543193139858836930004216781426067020900250000000000000000000000 : ℝ)*(1/3000 : ℝ)^2 := h.2.2.1.trans (by norm_num)
  exact ⟨le_trans (by norm_num) h1, le_of_sq_le_sq (le_of_mul_le_mul_left h4 (by norm_num)) (by norm_num),
    le_trans (by norm_num) h.1, h.2.1.trans (by norm_num)⟩

def claim6 : Prop :=
  (-373620275227 : ℝ) + (1025394651544 : ℝ) + (-690751119766 : ℝ) + (45655348456 : ℝ) + (-6678605007 : ℝ) = 0

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (-373620275227 : ℝ)*(0 : ℝ) + (1025394651544 : ℝ)*(923/20 : ℝ) + (-690751119766 : ℝ)*(1419/20 : ℝ) + (45655348456 : ℝ)*(3503/10 : ℝ) + (-6678605007 : ℝ)*(21421/10 : ℝ) = 0

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  0 < (25484041174374984303563824229808202047372551813337593642255072198627/6644825578956189839335134380308926566815693359375000000000000000000 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  (-176252453551 : ℝ) + (504702258837 : ℝ) + (-355120829623 : ℝ) + (30822741163 : ℝ) + (-4151716826 : ℝ) = 0

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (-176252453551 : ℝ)*(0 : ℝ) + (504702258837 : ℝ)*(923/20 : ℝ) + (-355120829623 : ℝ)*(1419/20 : ℝ) + (30822741163 : ℝ)*(3503/10 : ℝ) + (-4151716826 : ℝ)*(21421/10 : ℝ) = 0

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  0 < (1605007381988306571444880015684906438164362781641821700685423232759/415301598684761864958445898769307910425980834960937500000000000000 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  (-180101107864 : ℝ) + (935905018105 : ℝ) + (-638610199403 : ℝ) + (-245458547801 : ℝ) + (135144981895 : ℝ) + (-6880144932 : ℝ) = 0

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (-180101107864 : ℝ)*(0 : ℝ) + (935905018105 : ℝ)*(923/20 : ℝ) + (-638610199403 : ℝ)*(1419/20 : ℝ) + (-245458547801 : ℝ)*(621/5 : ℝ) + (135144981895 : ℝ)*(3503/10 : ℝ) + (-6880144932 : ℝ)*(21421/10 : ℝ) = 0

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  0 < (99347895780653784551651429140114540390201077487737057781994413807499/27686773245650790997229726584620527361732055664062500000000000000000 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  (-137845091004 : ℝ) + (908873858205 : ℝ) + (-567621348139 : ℝ) + (-359103250575 : ℝ) + (162176141795 : ℝ) + (-6480310282 : ℝ) = 0

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  (-137845091004 : ℝ)*(0 : ℝ) + (908873858205 : ℝ)*(923/20 : ℝ) + (-567621348139 : ℝ)*(1419/20 : ℝ) + (-359103250575 : ℝ)*(621/5 : ℝ) + (162176141795 : ℝ)*(3503/10 : ℝ) + (-6480310282 : ℝ)*(21421/10 : ℝ) = 0

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  0 < (14618475553728272841301493870519353972210055714120778569728668255943/4153015986847618649584458987693079104259808349609375000000000000000 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  (-214820901669 : ℝ) + (1779401812942 : ℝ) + (-1037129332396 : ℝ) + (-877744968110 : ℝ) + (362698187058 : ℝ) + (-12404797825 : ℝ) = 0

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  (-214820901669 : ℝ)*(0 : ℝ) + (1779401812942 : ℝ)*(923/20 : ℝ) + (-1037129332396 : ℝ)*(1419/20 : ℝ) + (-877744968110 : ℝ)*(621/5 : ℝ) + (362698187058 : ℝ)*(3503/10 : ℝ) + (-12404797825 : ℝ)*(21421/10 : ℝ) = 0

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  0 < (230646768709015033836084280233394052450445352011565185318681361330181/66448255789561898393351343803089265668156933593750000000000000000000 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  (-118071675735 : ℝ) + (459000169759 : ℝ) + (-124387355695 : ℝ) + (-291695519249 : ℝ) + (76524830241 : ℝ) + (-1370449321 : ℝ) = 0

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  (-118071675735 : ℝ)*(0 : ℝ) + (459000169759 : ℝ)*(923/20 : ℝ) + (-124387355695 : ℝ)*(1419/20 : ℝ) + (-291695519249 : ℝ)*(621/5 : ℝ) + (76524830241 : ℝ)*(3503/10 : ℝ) + (-1370449321 : ℝ)*(21421/10 : ℝ) = 0

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  0 < (292705154156377219175153217100457954483548518501659833571687553732991/83060319736952372991689179753861582085196166992187500000000000000000 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  (-1456874617259 : ℝ) + (2109594617866 : ℝ) + (-673510513600 : ℝ) + (32505382134 : ℝ) + (-11714869141 : ℝ) = 0

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  (-1456874617259 : ℝ)*(0 : ℝ) + (2109594617866 : ℝ)*(923/20 : ℝ) + (-673510513600 : ℝ)*(621/5 : ℝ) + (32505382134 : ℝ)*(3503/10 : ℝ) + (-11714869141 : ℝ)*(21421/10 : ℝ) = 0

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  0 < (285069921093803260069455695264250598121283628380585422650765138754881/66448255789561898393351343803089265668156933593750000000000000000000 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

theorem constraints : ((((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ ((claim9 ∧ claim10) ∧ (claim11 ∧ claim12)))) ∧ (((claim13 ∧ (claim14 ∧ claim15)) ∧ ((claim16 ∧ claim17) ∧ (claim18 ∧ claim19))) ∧ ((claim20 ∧ (claim21 ∧ claim22)) ∧ ((claim23 ∧ claim24) ∧ (claim25 ∧ claim26))))) :=
  ⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨⟨check9, check10⟩, ⟨check11, check12⟩⟩⟩⟩, ⟨⟨⟨check13, ⟨check14, check15⟩⟩, ⟨⟨check16, check17⟩, ⟨check18, check19⟩⟩⟩, ⟨⟨check20, ⟨check21, check22⟩⟩, ⟨⟨check23, check24⟩, ⟨check25, check26⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms MixingLaw.binary
#print axioms MixingLaw.complete
#print axioms MixingLaw.schur
#print axioms MixingLaw.disk
#print axioms MixingLaw.direction
#print axioms MixingLaw.polygon
#print axioms MixingLaw.chord
#print axioms MixingLaw.endpoint
#print axioms MixingLaw.speed
#print axioms MixingLaw.velocity
#print axioms MixingLaw.crossBound
#print axioms MixingLaw.product
#print axioms MixingLaw.box
#print axioms MixingLaw.absorb
#print axioms MixingLaw.separate
#print axioms MixingLaw.spectral
#print axioms MixingLaw.tangent
#print axioms BudgetLaw.harmonicFamily
#print axioms HierarchyLaw.ratio
