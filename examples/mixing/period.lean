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
  ∀ d : ℝ, (13019/46700 : ℝ) ≤ d + (110094888281644538051874664757721227092167060071854197/492383277569644225354820509195391747070312500000000000 : ℝ) → (947/5040 : ℝ) ≤ (110094888281644538051874664757721227092167060071854197/492383277569644225354820509195391747070312500000000000 : ℝ) - d → False

private theorem check1 : claim1 := by
  unfold claim1
  intro d hp hq
  linarith only [hp,hq]

def claim2 : Prop :=
  ∀ d : ℝ, (13019/46700 : ℝ) ≤ d + (110094888281644538051874664757721227092167060071854197/492383277569644225354820509195391747070312500000000000 : ℝ) → (947/5040 : ℝ) ≤ (110094888281644538051874664757721227092167060071854197/492383277569644225354820509195391747070312500000000000 : ℝ) - d → False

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
  ∀ u v : ℝ, 1/(6250 : ℝ) ≤ u → (263632482210421707746207133541421259545718666804236085326898370131454388235815223143/8225004694583791683254319313985883693000421678142606702090025000000000000000000000 : ℝ)*u ≤ v → u*v ≤ (2446170799007789579840090207585618514454086865971510439593750000000000000000000000000000000000000/854744050904525350949343590434322372988850544313780886412178832213406684152221747271957224922243543697 : ℝ) →
    (1/6250 : ℝ) ≤ u ∧ u ≤ (1/3125 : ℝ) ∧ (16/3125 : ℝ) ≤ v ∧ v ≤ (56/3125 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  intro u v h1 h2 h3
  have h := MixingLaw.box (T := (6250 : ℝ)) (by norm_num) h1 (by norm_num) h2 h3
  have h4 : (263632482210421707746207133541421259545718666804236085326898370131454388235815223143/8225004694583791683254319313985883693000421678142606702090025000000000000000000000 : ℝ)*u^2 ≤ (263632482210421707746207133541421259545718666804236085326898370131454388235815223143/8225004694583791683254319313985883693000421678142606702090025000000000000000000000 : ℝ)*(1/3125 : ℝ)^2 := h.2.2.1.trans (by norm_num)
  exact ⟨le_trans (by norm_num) h1, le_of_sq_le_sq (le_of_mul_le_mul_left h4 (by norm_num)) (by norm_num),
    le_trans (by norm_num) h.1, h.2.1.trans (by norm_num)⟩

def claim6 : Prop :=
  (-736466724445 : ℝ) + (2049540415946 : ℝ) + (-1392461737236 : ℝ) + (92559584054 : ℝ) + (-13171538319 : ℝ) = 0

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (-736466724445 : ℝ)*(0 : ℝ) + (2049540415946 : ℝ)*(923/20 : ℝ) + (-1392461737236 : ℝ)*(1419/20 : ℝ) + (92559584054 : ℝ)*(3503/10 : ℝ) + (-13171538319 : ℝ)*(21421/10 : ℝ) = 0

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  0 < (82973898906104910421520859748558633045063475583000156455165230991059/21263441852659807485872430016988565013810218750000000000000000000000 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  (-696612289461 : ℝ) + (2011011705664 : ℝ) + (-1428023467650 : ℝ) + (131088294336 : ℝ) + (-17464242889 : ℝ) = 0

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (-696612289461 : ℝ)*(0 : ℝ) + (2011011705664 : ℝ)*(923/20 : ℝ) + (-1428023467650 : ℝ)*(1419/20 : ℝ) + (131088294336 : ℝ)*(3503/10 : ℝ) + (-17464242889 : ℝ)*(21421/10 : ℝ) = 0

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  0 < (28007146793124018457760307263462153506337023561644118117910602264331/7087813950886602495290810005662855004603406250000000000000000000000 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  (-339022843269 : ℝ) + (1005264780898 : ℝ) + (-723577645532 : ℝ) + (65785219102 : ℝ) + (-8449511199 : ℝ) = 0

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (-339022843269 : ℝ)*(0 : ℝ) + (1005264780898 : ℝ)*(923/20 : ℝ) + (-723577645532 : ℝ)*(1419/20 : ℝ) + (65785219102 : ℝ)*(3503/10 : ℝ) + (-8449511199 : ℝ)*(21421/10 : ℝ) = 0

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  0 < (8354349805099504197826971623552134211610597510976280394891737262487/2126344185265980748587243001698856501381021875000000000000000000000 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  (-181023097329 : ℝ) + (941937921440 : ℝ) + (-680613288780 : ℝ) + (-202277624739 : ℝ) + (129112078560 : ℝ) + (-7135989152 : ℝ) = 0

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  (-181023097329 : ℝ)*(0 : ℝ) + (941937921440 : ℝ)*(923/20 : ℝ) + (-680613288780 : ℝ)*(1419/20 : ℝ) + (-202277624739 : ℝ)*(621/5 : ℝ) + (129112078560 : ℝ)*(3503/10 : ℝ) + (-7135989152 : ℝ)*(21421/10 : ℝ) = 0

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  0 < (4069533724678917496865533658038918635043562456952332940025829235649/1107470929826031639889189063384821094469282226562500000000000000000 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  (-96647442958 : ℝ) + (899192615834 : ℝ) + (-590403974004 : ℝ) + (-377993530793 : ℝ) + (171857384166 : ℝ) + (-6005052245 : ℝ) = 0

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  (-96647442958 : ℝ)*(0 : ℝ) + (899192615834 : ℝ)*(923/20 : ℝ) + (-590403974004 : ℝ)*(1419/20 : ℝ) + (-377993530793 : ℝ)*(621/5 : ℝ) + (171857384166 : ℝ)*(3503/10 : ℝ) + (-6005052245 : ℝ)*(21421/10 : ℝ) = 0

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  0 < (187385800680240525774592896905063839122617470827887800924862648563229/53158604631649518714681075042471412534525546875000000000000000000000 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  (-70201160901 : ℝ) + (879809224196 : ℝ) + (-538083524240 : ℝ) + (-456847102207 : ℝ) + (191240775804 : ℝ) + (-5918212652 : ℝ) = 0

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  (-70201160901 : ℝ)*(0 : ℝ) + (879809224196 : ℝ)*(923/20 : ℝ) + (-538083524240 : ℝ)*(1419/20 : ℝ) + (-456847102207 : ℝ)*(621/5 : ℝ) + (191240775804 : ℝ)*(3503/10 : ℝ) + (-5918212652 : ℝ)*(21421/10 : ℝ) = 0

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  0 < (46356143825111372082057200370946553594370541244167580854220339036209/13289651157912379678670268760617853133631386718750000000000000000000 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  (-144179839275 : ℝ) + (1753018466924 : ℝ) + (-1047715119334 : ℝ) + (-937892137170 : ℝ) + (389081533076 : ℝ) + (-12312904221 : ℝ) = 0

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  (-144179839275 : ℝ)*(0 : ℝ) + (1753018466924 : ℝ)*(923/20 : ℝ) + (-1047715119334 : ℝ)*(1419/20 : ℝ) + (-937892137170 : ℝ)*(621/5 : ℝ) + (389081533076 : ℝ)*(3503/10 : ℝ) + (-12312904221 : ℝ)*(21421/10 : ℝ) = 0

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  0 < (74408738416993963546210874273002039049169004515701007951278547031933/21263441852659807485872430016988565013810218750000000000000000000000 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

def claim27 : Prop :=
  (-745585925055 : ℝ) + (1877485830054 : ℝ) + (-1393593580034 : ℝ) + (264614169946 : ℝ) + (-2920494911 : ℝ) = 0

private theorem check27 : claim27 := by
  unfold claim27
  norm_num

def claim28 : Prop :=
  (-745585925055 : ℝ)*(0 : ℝ) + (1877485830054 : ℝ)*(923/20 : ℝ) + (-1393593580034 : ℝ)*(621/5 : ℝ) + (264614169946 : ℝ)*(3503/10 : ℝ) + (-2920494911 : ℝ)*(21421/10 : ℝ) = 0

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  0 < (132604494484757570440291021402693126548824328271424993688219492675709/35439069754433012476454050028314275023017031250000000000000000000000 : ℝ)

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
