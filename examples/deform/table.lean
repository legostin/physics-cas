-- Analytic expansion, lattice tail, input enumeration and interval construction are external.
-- Check the integer reduction, projected power sums and interval endpoint comparisons.
import PhysicsCAS.Deform

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

def claim0 : Prop :=
  (List.range 14).all (fun i => DeformLaw.Tables.small (i+2)) = true

private theorem check0 : claim0 := by
  unfold claim0
  exact DeformLaw.Tables.contributions

def claim1 : Prop :=
  (List.range 23).all (fun i => DeformLaw.Tables.safe (i+2)) = true

private theorem check1 : claim1 := by
  unfold claim1
  exact DeformLaw.Tables.errors

def claim2 : Prop :=
  DeformLaw.Tables.mass 2 = 179187 ∧
  (404068732686201199681/324000000000000000000:ℚ)*(179187/1000000:ℚ)^2 ≤ (200107/1000000:ℚ)^2 ∧
  0<(200107/1000000:ℚ) ∧ (200107/1000000:ℚ)<(3/4:ℚ)

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  DeformLaw.Tables.mass 3 = 274468 ∧
  (54655872347521/64000000000000:ℚ)*(68617/250000:ℚ)^2 ≤ (126821/500000:ℚ)^2 ∧
  0<(126821/500000:ℚ) ∧ (126821/500000:ℚ)<(3/4:ℚ)

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  DeformLaw.Tables.mass 4 = 412327 ∧
  (54655872347521/64000000000000:ℚ)*(412327/1000000:ℚ)^2 ≤ (4763/12500:ℚ)^2 ∧
  0<(4763/12500:ℚ) ∧ (4763/12500:ℚ)<(3/4:ℚ)

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  DeformLaw.Tables.mass 5 = 574189 ∧
  (54655872347521/64000000000000:ℚ)*(574189/1000000:ℚ)^2 ≤ (26531/50000:ℚ)^2 ∧
  0<(26531/50000:ℚ) ∧ (26531/50000:ℚ)<(3/4:ℚ)

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  DeformLaw.Tables.mass 6 = 711088 ∧
  (54655872347521/64000000000000:ℚ)*(44443/62500:ℚ)^2 ≤ (657131/1000000:ℚ)^2 ∧
  0<(657131/1000000:ℚ) ∧ (657131/1000000:ℚ)<(3/4:ℚ)

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  DeformLaw.Tables.mass 7 = 785744 ∧
  (54655872347521/64000000000000:ℚ)*(49109/62500:ℚ)^2 ≤ (363061/500000:ℚ)^2 ∧
  0<(363061/500000:ℚ) ∧ (363061/500000:ℚ)<(3/4:ℚ)

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  DeformLaw.Tables.mass 8 = 786965 ∧
  (54655872347521/64000000000000:ℚ)*(157393/200000:ℚ)^2 ≤ (727251/1000000:ℚ)^2 ∧
  0<(727251/1000000:ℚ) ∧ (727251/1000000:ℚ)<(3/4:ℚ)

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

def claim9 : Prop :=
  DeformLaw.Tables.mass 9 = 725987 ∧
  (54655872347521/64000000000000:ℚ)*(725987/1000000:ℚ)^2 ≤ (6709/10000:ℚ)^2 ∧
  0<(6709/10000:ℚ) ∧ (6709/10000:ℚ)<(3/4:ℚ)

private theorem check9 : claim9 := by
  unfold claim9
  decide +kernel

def claim10 : Prop :=
  DeformLaw.Tables.mass 10 = 625109 ∧
  (54655872347521/64000000000000:ℚ)*(625109/1000000:ℚ)^2 ≤ (144419/250000:ℚ)^2 ∧
  0<(144419/250000:ℚ) ∧ (144419/250000:ℚ)<(3/4:ℚ)

private theorem check10 : claim10 := by
  unfold claim10
  decide +kernel

def claim11 : Prop :=
  DeformLaw.Tables.mass 11 = 507598 ∧
  (54655872347521/64000000000000:ℚ)*(253799/500000:ℚ)^2 ≤ (234541/500000:ℚ)^2 ∧
  0<(234541/500000:ℚ) ∧ (234541/500000:ℚ)<(3/4:ℚ)

private theorem check11 : claim11 := by
  unfold claim11
  decide +kernel

def claim12 : Prop :=
  DeformLaw.Tables.mass 12 = 391863 ∧
  (54655872347521/64000000000000:ℚ)*(391863/1000000:ℚ)^2 ≤ (362129/1000000:ℚ)^2 ∧
  0<(362129/1000000:ℚ) ∧ (362129/1000000:ℚ)<(3/4:ℚ)

private theorem check12 : claim12 := by
  unfold claim12
  decide +kernel

def claim13 : Prop :=
  DeformLaw.Tables.mass 13 = 289465 ∧
  (8494748521221536058155058670713822930727157937379682709078175039119/8922203597642041171818408642863596469396725296974182128906250000000:ℚ)*(57893/200000:ℚ)^2 ≤ (141223/500000:ℚ)^2 ∧
  0<(141223/500000:ℚ) ∧ (141223/500000:ℚ)<(3/4:ℚ)

private theorem check13 : claim13 := by
  unfold claim13
  decide +kernel

def claim14 : Prop :=
  DeformLaw.Tables.mass 14 = 205658 ∧
  (66104936370387800904653578635343180895889296532765590972433424620241/54095081296707160009332275390625000000000000000000000000000000000000:ℚ)*(102829/500000:ℚ)^2 ≤ (45469/200000:ℚ)^2 ∧
  0<(45469/200000:ℚ) ∧ (45469/200000:ℚ)<(3/4:ℚ)

private theorem check14 : claim14 := by
  unfold claim14
  decide +kernel

def claim15 : Prop :=
  DeformLaw.Tables.mass 15 = 141139 ∧
  (520057933988325682755360222320582137661836456231508142330139943741363778693879/327512762364101512056193882082671526349315627157920971512794494628906250000000:ℚ)*(141139/1000000:ℚ)^2 ≤ (177853/1000000:ℚ)^2 ∧
  0<(177853/1000000:ℚ) ∧ (177853/1000000:ℚ)<(3/4:ℚ)

private theorem check15 : claim15 := by
  unfold claim15
  decide +kernel

def claim16 : Prop :=
  DeformLaw.Tables.mass 16 = 638520 ∧
  (12726337702628317782706420000406965490722799920441235750960854563294913028417913009/6103515625000000000000000000000000000000000000000000000000000000000000000000000000:ℚ)*(15963/25000:ℚ)^2 ≤ (230503/250000:ℚ)^2 ∧
  0<(230503/250000:ℚ) ∧ (230503/250000:ℚ)<(15/16:ℚ)

private theorem check16 : claim16 := by
  unfold claim16
  decide +kernel

def claim17 : Prop :=
  DeformLaw.Tables.mass 17 = 489586 ∧
  (27118485666255704970913444741999743843787619139578807984304761841437629850431/9815875629117636598925513928679121314346822657626034924760460853576660156250:ℚ)*(244793/500000:ℚ)^2 ≤ (406881/500000:ℚ)^2 ∧
  0<(406881/500000:ℚ) ∧ (406881/500000:ℚ)<(15/16:ℚ)

private theorem check17 : claim17 := by
  unfold claim17
  decide +kernel

def claim18 : Prop :=
  DeformLaw.Tables.mass 18 = 374000 ∧
  (224716173480299644623568643315286681986479353297013808792665625458588202450853851444071641/60910391478244278323893414916849241495132446289062500000000000000000000000000000000000000:ℚ)*(187/500:ℚ)^2 ≤ (359181/500000:ℚ)^2 ∧
  0<(359181/500000:ℚ) ∧ (359181/500000:ℚ)<(15/16:ℚ)

private theorem check18 : claim18 := by
  unfold claim18
  decide +kernel

def claim19 : Prop :=
  DeformLaw.Tables.mass 19 = 285054 ∧
  (5988443105066453325302266266648966250036447381184503932397234046930254861468405767971098191206079/1207252288967555099382095949925236097304326963895470615009686277119271835545077919960021972656250:ℚ)*(142527/500000:ℚ)^2 ≤ (634871/1000000:ℚ)^2 ∧
  0<(634871/1000000:ℚ) ∧ (634871/1000000:ℚ)<(15/16:ℚ)

private theorem check19 : claim19 := by
  unfold claim19
  decide +kernel

def claim20 : Prop :=
  DeformLaw.Tables.mass 20 = 216979 ∧
  (136549546381614591725357366346804734869806349594620238214657433579454612386575667336054311069641/20351192884068056098161033216000000000000000000000000000000000000000000000000000000000000000000:ℚ)*(216979/1000000:ℚ)^2 ≤ (562041/1000000:ℚ)^2 ∧
  0<(562041/1000000:ℚ) ∧ (562041/1000000:ℚ)<(15/16:ℚ)

private theorem check20 : claim20 := by
  unfold claim20
  decide +kernel

def claim21 : Prop :=
  DeformLaw.Tables.mass 21 = 165035 ∧
  (31964619607715088510126136694526916703675378336842701733875878003749486703667147786995042955534615377161518/3503246160812042677309323958224790328200654854691289429392670709724477706714651503716595470905303955078125:ℚ)*(33007/200000:ℚ)^2 ≤ (31157/62500:ℚ)^2 ∧
  0<(31157/62500:ℚ) ∧ (31157/62500:ℚ)<(15/16:ℚ)

private theorem check21 : claim21 := by
  unfold claim21
  decide +kernel

def claim22 : Prop :=
  DeformLaw.Tables.mass 22 = 125456 ∧
  (113396757735501185253353662312238582112799908227109496900456076688928789251912721601426713349347606721394839769/9095800150377424711310361075607908734081637050062417984008789062500000000000000000000000000000000000000000000:ℚ)*(7841/62500:ℚ)^2 ≤ (442967/1000000:ℚ)^2 ∧
  0<(442967/1000000:ℚ) ∧ (442967/1000000:ℚ)<(15/16:ℚ)

private theorem check22 : claim22 := by
  unfold claim22
  decide +kernel

def claim23 : Prop :=
  DeformLaw.Tables.mass 23 = 95323 ∧
  (32548376463380820840228763231228313460382889734832918223162338442581281147627768651703787652916416826734935902/1902658663228568555703200704834947018444896038762140668347898518554701940974638318948564119637012481689453125:ℚ)*(95323/1000000:ℚ)^2 ≤ (19713/50000:ℚ)^2 ∧
  0<(19713/50000:ℚ) ∧ (19713/50000:ℚ)<(15/16:ℚ)

private theorem check23 : claim23 := by
  unfold claim23
  decide +kernel

def claim24 : Prop :=
  DeformLaw.Tables.mass 24 = 72382 ∧
  (77082991248091246487767324318832304246987113524481811220872318740731792428580038296216907150605358413446041983220467961/3271279061599963015296637435348003575562240000000000000000000000000000000000000000000000000000000000000000000000000000:ℚ)*(36191/500000:ℚ)^2 ≤ (351359/1000000:ℚ)^2 ∧
  0<(351359/1000000:ℚ) ∧ (351359/1000000:ℚ)<(1/2:ℚ)

private theorem check24 : claim24 := by
  unfold claim24
  decide +kernel

def claim25 : Prop :=
  (49:ℚ)*(20258562396403151005532753586290688/34694469519536141888238489627838134765625:ℚ)≤((3:ℚ)/500)^2 ∧
  (61/50:ℚ)*(77/100:ℚ)/2+3/500 = (4757/10000:ℚ) ∧
  (4757/10000:ℚ)<1/2

private theorem check25 : claim25 := by
  unfold claim25
  decide +kernel

theorem constraints : ((((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ ((claim9 ∧ claim10) ∧ (claim11 ∧ claim12)))) ∧ (((claim13 ∧ (claim14 ∧ claim15)) ∧ (claim16 ∧ (claim17 ∧ claim18))) ∧ ((claim19 ∧ (claim20 ∧ claim21)) ∧ ((claim22 ∧ claim23) ∧ (claim24 ∧ claim25))))) :=
  ⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨⟨check9, check10⟩, ⟨check11, check12⟩⟩⟩⟩, ⟨⟨⟨check13, ⟨check14, check15⟩⟩, ⟨check16, ⟨check17, check18⟩⟩⟩, ⟨⟨check19, ⟨check20, check21⟩⟩, ⟨⟨check22, check23⟩, ⟨check24, check25⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms SortedMoments.stability
#print axioms DeformLaw.roots
#print axioms DeformLaw.recover
#print axioms DeformLaw.gram
#print axioms DeformLaw.probes
#print axioms DeformLaw.mask
#print axioms DeformLaw.primitive
#print axioms DeformLaw.leading
#print axioms DeformLaw.disk
#print axioms DeformLaw.real_part
#print axioms DeformLaw.cauchy
#print axioms DeformLaw.endpoints
#print axioms DeformLaw.wall_step
#print axioms DeformLaw.count_zeros
#print axioms DeformLaw.short_ratio
#print axioms DeformLaw.shell_step
#print axioms DeformLaw.barrier
#print axioms DeformLaw.high_step
#print axioms DeformLaw.high_tail
#print axioms DeformLaw.wall_seed
#print axioms DeformLaw.large
#print axioms DeformLaw.Tables.contributions
#print axioms DeformLaw.Tables.errors
#print axioms DeformLaw.Tables.mark
#print axioms DeformLaw.PolygonPair.offset
#print axioms DeformLaw.PolygonPair.separation
