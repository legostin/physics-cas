-- Real scalar consequences for a compiled test. Data, trigonometric intervals,
-- subdivision and checking the individual integer matrices remain external.
import PhysicsCAS.Mixing

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (5387881/418366620 : ℝ) * (467/10 : ℝ) * (126/5 : ℝ) = 2 * (5387881/711000 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  ∀ d : ℝ, (13019/46700 : ℝ) ≤ d + (330284664844933614155623994273163681276501180215562591/1538697742405138204233814091235599209594726562500000000 : ℝ) → (947/5040 : ℝ) ≤ (330284664844933614155623994273163681276501180215562591/1538697742405138204233814091235599209594726562500000000 : ℝ) - d → False

private theorem check1 : claim1 := by
  unfold claim1
  intro d hp hq
  linarith only [hp,hq]

def claim2 : Prop :=
  ∀ d : ℝ, (13019/46700 : ℝ) ≤ d + (330284664844933614155623994273163681276501180215562591/1538697742405138204233814091235599209594726562500000000 : ℝ) → (947/5040 : ℝ) ≤ (330284664844933614155623994273163681276501180215562591/1538697742405138204233814091235599209594726562500000000 : ℝ) - d → False

private theorem check2 : claim2 := by
  unfold claim2
  intro d hp hq
  linarith only [hp,hq]

def claim3 : Prop :=
  (1+(263632482210421707746207133541421259545718666804236085326898370131454388235815223143/8225004694583791683254319313985883693000421678142606702090025000000000000000000000 : ℝ)^2)*(110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ) ≤ 2*(263632482210421707746207133541421259545718666804236085326898370131454388235815223143/8225004694583791683254319313985883693000421678142606702090025000000000000000000000 : ℝ)*(5387881/418366620 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  (2446170799007789579840090207585618514454086865971510439593750000000000000000000000000000000000000/854744050904525350949343590434322372988850544313780886412178832213406684152221747271957224922243543697 : ℝ)*(157079632679489661923/25000000000000000000 : ℝ)^2*((5387881/711000 : ℝ)-(110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ)*(467/10 : ℝ)*(126/5 : ℝ)/2) = (110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  ∀ u v : ℝ, 1/(6000 : ℝ) ≤ u → (263632482210421707746207133541421259545718666804236085326898370131454388235815223143/8225004694583791683254319313985883693000421678142606702090025000000000000000000000 : ℝ)*u ≤ v → u*v ≤ (2446170799007789579840090207585618514454086865971510439593750000000000000000000000000000000000000/854744050904525350949343590434322372988850544313780886412178832213406684152221747271957224922243543697 : ℝ) →
    (1/6000 : ℝ) ≤ u ∧ u ≤ (1/3000 : ℝ) ∧ (2/375 : ℝ) ≤ v ∧ v ≤ (13/750 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  intro u v h1 h2 h3
  have h := MixingLaw.box (T := (6000 : ℝ)) (by norm_num) h1 (by norm_num) h2 h3
  have h4 : (263632482210421707746207133541421259545718666804236085326898370131454388235815223143/8225004694583791683254319313985883693000421678142606702090025000000000000000000000 : ℝ)*u^2 ≤ (263632482210421707746207133541421259545718666804236085326898370131454388235815223143/8225004694583791683254319313985883693000421678142606702090025000000000000000000000 : ℝ)*(1/3000 : ℝ)^2 := h.2.2.1.trans (by norm_num)
  exact ⟨le_trans (by norm_num) h1, le_of_sq_le_sq (le_of_mul_le_mul_left h4 (by norm_num)) (by norm_num),
    le_trans (by norm_num) h.1, h.2.1.trans (by norm_num)⟩

def claim6 : Prop :=
  (-769916058379 : ℝ) + (2052516821054 : ℝ) + (-1358303639268 : ℝ) + (89583178946 : ℝ) + (-13880302353 : ℝ) = 0

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (-769916058379 : ℝ)*(0 : ℝ) + (2052516821054 : ℝ)*(923/20 : ℝ) + (-1358303639268 : ℝ)*(1419/20 : ℝ) + (89583178946 : ℝ)*(3503/10 : ℝ) + (-13880302353 : ℝ)*(21421/10 : ℝ) = 0

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  0 < (253555786651615229923676333648404498447968357975429995229747463836167/66448255789561898393351343803089265668156933593750000000000000000000 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  (-735470077331 : ℝ) + (2022363464720 : ℝ) + (-1389501569246 : ℝ) + (119736535280 : ℝ) + (-17128353423 : ℝ) = 0

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (-735470077331 : ℝ)*(0 : ℝ) + (2022363464720 : ℝ)*(923/20 : ℝ) + (-1389501569246 : ℝ)*(1419/20 : ℝ) + (119736535280 : ℝ)*(3503/10 : ℝ) + (-17128353423 : ℝ)*(21421/10 : ℝ) = 0

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  0 < (5180391395010638921480773792185204820694745074832750047439325815749/1356086852848202008027578444961005421799121093750000000000000000000 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  (-286209564811 : ℝ) + (1863132431952 : ℝ) + (-1345289910506 : ℝ) + (-498290203802 : ℝ) + (278967568048 : ℝ) + (-12310320881 : ℝ) = 0

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (-286209564811 : ℝ)*(0 : ℝ) + (1863132431952 : ℝ)*(923/20 : ℝ) + (-1345289910506 : ℝ)*(1419/20 : ℝ) + (-498290203802 : ℝ)*(621/5 : ℝ) + (278967568048 : ℝ)*(3503/10 : ℝ) + (-12310320881 : ℝ)*(21421/10 : ℝ) = 0

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  0 < (385676598964921481431855756570615437221846448242450679335173869923741/110747092982603163988918906338482109446928222656250000000000000000000 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  (-146338037411 : ℝ) + (1796222953086 : ℝ) + (-1183895056844 : ℝ) + (-802339577908 : ℝ) + (345877046914 : ℝ) + (-9527327837 : ℝ) = 0

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  (-146338037411 : ℝ)*(0 : ℝ) + (1796222953086 : ℝ)*(923/20 : ℝ) + (-1183895056844 : ℝ)*(1419/20 : ℝ) + (-802339577908 : ℝ)*(621/5 : ℝ) + (345877046914 : ℝ)*(3503/10 : ℝ) + (-9527327837 : ℝ)*(21421/10 : ℝ) = 0

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  0 < (1119026004850855356033466758567676980754621045635664785479904132553207/332241278947809491966756719015446328340784667968750000000000000000000 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  (-167486443735 : ℝ) + (1792207158216 : ℝ) + (-1126942230146 : ℝ) + (-837739965350 : ℝ) + (349892841784 : ℝ) + (-9931360769 : ℝ) = 0

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  (-167486443735 : ℝ)*(0 : ℝ) + (1792207158216 : ℝ)*(923/20 : ℝ) + (-1126942230146 : ℝ)*(1419/20 : ℝ) + (-837739965350 : ℝ)*(621/5 : ℝ) + (349892841784 : ℝ)*(3503/10 : ℝ) + (-9931360769 : ℝ)*(21421/10 : ℝ) = 0

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  0 < (25000174396418441266888754319635783321248282017147505132184105440243/7383139532173544265927927089232140629795214843750000000000000000000 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  (-28138124955 : ℝ) + (442474917888 : ℝ) + (-270117996002 : ℝ) + (-235097317206 : ℝ) + (93050082112 : ℝ) + (-2171561837 : ℝ) = 0

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  (-28138124955 : ℝ)*(0 : ℝ) + (442474917888 : ℝ)*(923/20 : ℝ) + (-270117996002 : ℝ)*(1419/20 : ℝ) + (-235097317206 : ℝ)*(621/5 : ℝ) + (93050082112 : ℝ)*(3503/10 : ℝ) + (-2171561837 : ℝ)*(21421/10 : ℝ) = 0

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  0 < (3799989735438091494616292095455273063779551273095969651273876575363/1137812599136333876598481914436460028564331054687500000000000000000 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  (-508366128651 : ℝ) + (1909513481046 : ℝ) + (-978320204680 : ℝ) + (-646104529042 : ℝ) + (232586518954 : ℝ) + (-9309137627 : ℝ) = 0

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  (-508366128651 : ℝ)*(0 : ℝ) + (1909513481046 : ℝ)*(923/20 : ℝ) + (-978320204680 : ℝ)*(1419/20 : ℝ) + (-646104529042 : ℝ)*(621/5 : ℝ) + (232586518954 : ℝ)*(3503/10 : ℝ) + (-9309137627 : ℝ)*(21421/10 : ℝ) = 0

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  0 < (1198759557045066177429455921652657303960123625523814679871019540015673/332241278947809491966756719015446328340784667968750000000000000000000 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

def claim27 : Prop :=
  (-496314244075 : ℝ) + (1864047408546 : ℝ) + (-504373724960 : ℝ) + (-1138498645436 : ℝ) + (278052591454 : ℝ) + (-2913385529 : ℝ) = 0

private theorem check27 : claim27 := by
  unfold claim27
  norm_num

def claim28 : Prop :=
  (-496314244075 : ℝ)*(0 : ℝ) + (1864047408546 : ℝ)*(923/20 : ℝ) + (-504373724960 : ℝ)*(1419/20 : ℝ) + (-1138498645436 : ℝ)*(621/5 : ℝ) + (278052591454 : ℝ)*(3503/10 : ℝ) + (-2913385529 : ℝ)*(21421/10 : ℝ) = 0

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  0 < (131092504508606584940447994372138610993306738380646779541586308044811/36915697660867721329639635446160703148976074218750000000000000000000 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  norm_num

theorem constraints : ((((claim0 ∧ (claim1 ∧ claim2)) ∧ ((claim3 ∧ claim4) ∧ (claim5 ∧ claim6))) ∧ (((claim7 ∧ claim8) ∧ (claim9 ∧ claim10)) ∧ ((claim11 ∧ claim12) ∧ (claim13 ∧ claim14)))) ∧ (((claim15 ∧ (claim16 ∧ claim17)) ∧ ((claim18 ∧ claim19) ∧ (claim20 ∧ claim21))) ∧ (((claim22 ∧ claim23) ∧ (claim24 ∧ claim25)) ∧ ((claim26 ∧ claim27) ∧ (claim28 ∧ claim29))))) :=
  ⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨⟨check3, check4⟩, ⟨check5, check6⟩⟩⟩, ⟨⟨⟨check7, check8⟩, ⟨check9, check10⟩⟩, ⟨⟨check11, check12⟩, ⟨check13, check14⟩⟩⟩⟩, ⟨⟨⟨check15, ⟨check16, check17⟩⟩, ⟨⟨check18, check19⟩, ⟨check20, check21⟩⟩⟩, ⟨⟨⟨check22, check23⟩, ⟨check24, check25⟩⟩, ⟨⟨check26, check27⟩, ⟨check28, check29⟩⟩⟩⟩⟩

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
