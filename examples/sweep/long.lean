-- Uniform lower bounds from aggregated contrasts. Clock preprocessing, prices,
-- regressions and evaluations of held measurements are external.
import PhysicsCAS.Sweep

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (18876935528639014382681482259183 : ℝ) (18876935528639014382681482259183 : ℝ) (18876935528639014382681482259183 : ℝ) (37427326582919591194864861820000000 : ℝ) (18139677787156958676282416670000000 : ℝ) ∧
      SweepLaw.Cut a b k (1024648596385934553181 : ℝ) (-902857807241471262164 : ℝ) (902857807241471262164 : ℝ) (2437581434075088210000000 : ℝ) (1151588357788278050000000 : ℝ) ∧
      SweepLaw.Cut a b k (-3821668023974763435949349812669 : ℝ) (3821668023974763435949349812669 : ℝ) (3821668023974763435949349812669 : ℝ) (8923610311525658585975115577500000 : ℝ) (4277081124151178102132758525000000 : ℝ) ∧
      SweepLaw.Cut a b k (-583391347479326764453639315363 : ℝ) (-583391347479326764453639315363 : ℝ) (583391347479326764453639315363 : ℝ) (1759693988075314379366204195000000 : ℝ) (836822300819784530739109000000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check0 : claim0 := by
  unfold claim0
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim1 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (6351365974819215676518560748161 : ℝ) (6351365974819215676518560748161 : ℝ) (6351365974819215676518560748161 : ℝ) (13232270470816900856864733161500000 : ℝ) (6360666862940224885046964149000000 : ℝ) ∧
      SweepLaw.Cut a b k (606115161410660753521 : ℝ) (-550090612688829883032 : ℝ) (550090612688829883032 : ℝ) (1497353101684742185000000 : ℝ) (704348619434645590000000 : ℝ) ∧
      SweepLaw.Cut a b k (-273882672047117085130386566447 : ℝ) (273882672047117085130386566447 : ℝ) (273882672047117085130386566447 : ℝ) (668715711862252539054031190375000 : ℝ) (319120194903666476475841153500000 : ℝ) ∧
      SweepLaw.Cut a b k (-19823184040780185558002522698823 : ℝ) (-19823184040780185558002522698823 : ℝ) (19823184040780185558002522698823 : ℝ) (59244003677086460568954744305000000 : ℝ) (28038558184584479063078751860000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check1 : claim1 := by
  unfold claim1
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim2 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (8337270897015340479541493814079 : ℝ) (8337270897015340479541493814079 : ℝ) (8337270897015340479541493814079 : ℝ) (8311581732109183153105272137625000 : ℝ) (4085370932911019657466993911750000 : ℝ) ∧
      SweepLaw.Cut a b k (82942188598547008788893912312229 : ℝ) (-82942188598547008788893912312229 : ℝ) (82942188598547008788893912312229 : ℝ) (111378017880304578569984988530000000 : ℝ) (53141998354280175628955495360000000 : ℝ) ∧
      SweepLaw.Cut a b k (-20184028843097548600462 : ℝ) (6484485441217534283601 : ℝ) (6484485441217534283601 : ℝ) (12045847567038216870000000 : ℝ) (5798074833344888630000000 : ℝ) ∧
      SweepLaw.Cut a b k (-61237192752939685024771433272119 : ℝ) (-61237192752939685024771433272119 : ℝ) (61237192752939685024771433272119 : ℝ) (96335059320662901911154867445000000 : ℝ) (46052307879441200408551031215000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check2 : claim2 := by
  unfold claim2
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim3 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (292263139197766343027884771350639 : ℝ) (292263139197766343027884771350639 : ℝ) (292263139197766343027884771350639 : ℝ) (304345929430946789915419016545000000 : ℝ) (147024337659720731704733357840000000 : ℝ) ∧
      SweepLaw.Cut a b k (86087184650659202912528079990549 : ℝ) (-86087184650659202912528079990549 : ℝ) (86087184650659202912528079990549 : ℝ) (116735256880785244781552584565000000 : ℝ) (55292144408827184566589868560000000 : ℝ) ∧
      SweepLaw.Cut a b k (-23487539523711336158441 : ℝ) (6524893466335501728681 : ℝ) (6524893466335501728681 : ℝ) (12516642531526351790000000 : ℝ) (5990563758463314430000000 : ℝ) ∧
      SweepLaw.Cut a b k (-17203012585629611290751409660421 : ℝ) (-17203012585629611290751409660421 : ℝ) (17203012585629611290751409660421 : ℝ) (26572690075974918081889176985000000 : ℝ) (12597618972475312711313216385000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check3 : claim3 := by
  unfold claim3
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim4 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (838430252459128682571394066228717 : ℝ) (838430252459128682571394066228717 : ℝ) (838430252459128682571394066228717 : ℝ) (920280225113706300475232343000000000 : ℝ) (440931785037645176513972740070000000 : ℝ) ∧
      SweepLaw.Cut a b k (726618614059016522756655860343629 : ℝ) (-726618614059016522756655860343629 : ℝ) (726618614059016522756655860343629 : ℝ) (994487444650598619619789336060000000 : ℝ) (468510091352053328397157556810000000 : ℝ) ∧
      SweepLaw.Cut a b k (-26871963565827513062638925276307 : ℝ) (26871963565827513062638925276307 : ℝ) (26871963565827513062638925276307 : ℝ) (36760651414143742076273526250000000 : ℝ) (17525666049736748213768080040000000 : ℝ) ∧
      SweepLaw.Cut a b k (-318903652912767787158538588449527 : ℝ) (-318903652912767787158538588449527 : ℝ) (318903652912767787158538588449527 : ℝ) (486799602949318158309020278130000000 : ℝ) (229473844711435820071407295000000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check4 : claim4 := by
  unfold claim4
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim5 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (966327200397740873853899150520091 : ℝ) (966327200397740873853899150520091 : ℝ) (966327200397740873853899150520091 : ℝ) (493017346128530920437260506200000000 : ℝ) (240459746007174259097707535330000000 : ℝ) ∧
      SweepLaw.Cut a b k (12647712013345929469149362152813 : ℝ) (-12647712013345929469149362152813 : ℝ) (12647712013345929469149362152813 : ℝ) (7892057610710885109365014154375000 : ℝ) (3816401294584836441998666206562500 : ℝ) ∧
      SweepLaw.Cut a b k (-8847416008028308241008 : ℝ) (3130489465291703206293 : ℝ) (3130489465291703206293 : ℝ) (3048894281277044780000000 : ℝ) (1461457263472217010000000 : ℝ) ∧
      SweepLaw.Cut a b k (-105053486898627938223537741204107 : ℝ) (-105053486898627938223537741204107 : ℝ) (105053486898627938223537741204107 : ℝ) (82056685122026974015203438711000000 : ℝ) (38998982076667309782357106891000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check5 : claim5 := by
  unfold claim5
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim6 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (1014586015375427469931012026201451 : ℝ) (1014586015375427469931012026201451 : ℝ) (1014586015375427469931012026201451 : ℝ) (536131096466354990841426303170000000 : ℝ) (258677462252862444044398005780000000 : ℝ) ∧
      SweepLaw.Cut a b k (2402134613847319857992501236275833 : ℝ) (-2402134613847319857992501236275833 : ℝ) (2402134613847319857992501236275833 : ℝ) (1500347821452996542927337667610000000 : ℝ) (721173138669816236670641645320000000 : ℝ) ∧
      SweepLaw.Cut a b k (-23859009074915929992273 : ℝ) (6604892170220759899790 : ℝ) (6604892170220759899790 : ℝ) (6619544288944260061250000 : ℝ) (3156324228136745263750000 : ℝ) ∧
      SweepLaw.Cut a b k (-1696511806168351304377785528118849 : ℝ) (-1696511806168351304377785528118849 : ℝ) (1696511806168351304377785528118849 : ℝ) (1303969788821886256908149515610000000 : ℝ) (614708824599712827942138066700000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check6 : claim6 := by
  unfold claim6
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim7 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (575149653163930003724300320163193 : ℝ) (575149653163930003724300320163193 : ℝ) (575149653163930003724300320163193 : ℝ) (318702805707036030092857978200000000 : ℝ) (153667724453990908345943695930000000 : ℝ) ∧
      SweepLaw.Cut a b k (75735468800293368960653439902211 : ℝ) (-75735468800293368960653439902211 : ℝ) (75735468800293368960653439902211 : ℝ) (52549023224486096317544542650000000 : ℝ) (24905648179797869675264524040000000 : ℝ) ∧
      SweepLaw.Cut a b k (-532146054353512968476103 : ℝ) (115767660246650068894671 : ℝ) (115767660246650068894671 : ℝ) (118514863672576368420000000 : ℝ) (56293365414714278870000000 : ℝ) ∧
      SweepLaw.Cut a b k (-743076433460694994439831717658089 : ℝ) (-743076433460694994439831717658089 : ℝ) (743076433460694994439831717658089 : ℝ) (568889529489664124781841317000000000 : ℝ) (266602633383782751375345863030000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check7 : claim7 := by
  unfold claim7
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim8 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (746873684207179734432833724049089 : ℝ) (746873684207179734432833724049089 : ℝ) (746873684207179734432833724049089 : ℝ) (420510677509923760966646938520000000 : ℝ) (203443517679817395649701715080000000 : ℝ) ∧
      SweepLaw.Cut a b k (211959767197097346929379854144173 : ℝ) (-211959767197097346929379854144173 : ℝ) (211959767197097346929379854144173 : ℝ) (145376769944536208341640758140000000 : ℝ) (68176511051596715418321070790000000 : ℝ) ∧
      SweepLaw.Cut a b k (-43563201510524304307807 : ℝ) (7941869034225052760566 : ℝ) (7941869034225052760566 : ℝ) (8151338441794493510000000 : ℝ) (3858962845160987530000000 : ℝ) ∧
      SweepLaw.Cut a b k (-36185915613465528607617 : ℝ) (-38492828073001889351237 : ℝ) (36185915613465528607617 : ℝ) (27787451713336935200000000 : ℝ) (12961254880286294690000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check8 : claim8 := by
  unfold claim8
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim9 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (854660815017654438764757253579371 : ℝ) (854660815017654438764757253579371 : ℝ) (854660815017654438764757253579371 : ℝ) (470490117482449964502780833205000000 : ℝ) (229214654184380526205289215505000000 : ℝ) ∧
      SweepLaw.Cut a b k (13590211160088352939439 : ℝ) (-16960865016017413671438 : ℝ) (13590211160088352939439 : ℝ) (9152749189764528205000000 : ℝ) (4290912398943730165000000 : ℝ) ∧
      SweepLaw.Cut a b k (-60269723866452809362777 : ℝ) (10565166210439458521244 : ℝ) (10565166210439458521244 : ℝ) (10397336906873027465000000 : ℝ) (4914370411560583080000000 : ℝ) ∧
      SweepLaw.Cut a b k (-20732221959932200437914 : ℝ) (-28890743627980838493657 : ℝ) (20732221959932200437914 : ℝ) (15682579520988700735000000 : ℝ) (7310656152905333410000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check9 : claim9 := by
  unfold claim9
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim10 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (327751402319821077708642921403201 : ℝ) (327751402319821077708642921403201 : ℝ) (327751402319821077708642921403201 : ℝ) (196827863492935165322855873005000000 : ℝ) (96989417503946422910735377395000000 : ℝ) ∧
      SweepLaw.Cut a b k (3477968336830828061813 : ℝ) (-5555432390736812379563 : ℝ) (3477968336830828061813 : ℝ) (2279360683632564800000000 : ℝ) (1071467178738966592500000 : ℝ) ∧
      SweepLaw.Cut a b k (-10079633181705230970355 : ℝ) (1687015860477320380549 : ℝ) (1687015860477320380549 : ℝ) (1607107604197913515000000 : ℝ) (758677642240193693750000 : ℝ) ∧
      SweepLaw.Cut a b k (-5731875116224612958703 : ℝ) (-10011329191174871635391 : ℝ) (5731875116224612958703 : ℝ) (4271762781966501610000000 : ℝ) (1990155540777324857500000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check10 : claim10 := by
  unfold claim10
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim11 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (707824246531344898916118947000199 : ℝ) (707824246531344898916118947000199 : ℝ) (707824246531344898916118947000199 : ℝ) (410325754323264369643181184690000000 : ℝ) (203961437623287077487100708240000000 : ℝ) ∧
      SweepLaw.Cut a b k (28638137902539262938641 : ℝ) (-57911037188692755394161 : ℝ) (28638137902539262938641 : ℝ) (18079424069345002610000000 : ℝ) (8532888162038658140000000 : ℝ) ∧
      SweepLaw.Cut a b k (-208697609835111199113095 : ℝ) (33306095097531874412286 : ℝ) (33306095097531874412286 : ℝ) (30889108911631719620000000 : ℝ) (14567466703393123890000000 : ℝ) ∧
      SweepLaw.Cut a b k (-49084080923332845706686 : ℝ) (-103642773387924388678877 : ℝ) (49084080923332845706686 : ℝ) (36019686939907075430000000 : ℝ) (16770321963808787240000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check11 : claim11 := by
  unfold claim11
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim12 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (787112242242668265166022869032397 : ℝ) (787112242242668265166022869032397 : ℝ) (787112242242668265166022869032397 : ℝ) (857858702785151744466968150990000000 : ℝ) (420269116830180565035484185270000000 : ℝ) ∧
      SweepLaw.Cut a b k (15652284245665179495334 : ℝ) (-72459497319880397864125 : ℝ) (15652284245665179495334 : ℝ) (19071853443158684430000000 : ℝ) (8976307845114933340000000 : ℝ) ∧
      SweepLaw.Cut a b k (-72342220719324512599898 : ℝ) (6798166836440864267301 : ℝ) (6798166836440864267301 : ℝ) (11257170312986216620000000 : ℝ) (5297760281832184890000000 : ℝ) ∧
      SweepLaw.Cut a b k (-26817185325222866432459 : ℝ) (-126207507064686066312508 : ℝ) (26817185325222866432459 : ℝ) (36198752544452630930000000 : ℝ) (16830870457569969650000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check12 : claim12 := by
  unfold claim12
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim13 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (200491142457123141831025132485467 : ℝ) (200491142457123141831025132485467 : ℝ) (200491142457123141831025132485467 : ℝ) (210399919412981430960297571200000000 : ℝ) (103541666185011052307097968110000000 : ℝ) ∧
      SweepLaw.Cut a b k (1343203013344735119551 : ℝ) (-6858620095465866276170 : ℝ) (1343203013344735119551 : ℝ) (1595227869630073520000000 : ℝ) (752852987529277615000000 : ℝ) ∧
      SweepLaw.Cut a b k (-60848676656147411049255 : ℝ) (5551937810267733718449 : ℝ) (5551937810267733718449 : ℝ) (9090739072699755700000000 : ℝ) (4276846616115416485000000 : ℝ) ∧
      SweepLaw.Cut a b k (-37834265391 : ℝ) (-138676427967 : ℝ) (27893225607 : ℝ) (37437730000000 : ℝ) (17405755000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check13 : claim13 := by
  unfold claim13
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim14 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (51118005314050379267307944633449 : ℝ) (51118005314050379267307944633449 : ℝ) (51118005314050379267307944633449 : ℝ) (51457586830261631334714941603125000 : ℝ) (25443900663081457818932432335625000 : ℝ) ∧
      SweepLaw.Cut a b k (4168951642030023864997 : ℝ) (-23515328492714920745814 : ℝ) (4168951642030023864997 : ℝ) (4821021424755095210000000 : ℝ) (2281895716164986675000000 : ℝ) ∧
      SweepLaw.Cut a b k (-33808304949853027568463 : ℝ) (3002779368510173297191 : ℝ) (3002779368510173297191 : ℝ) (4862304539312806997500000 : ℝ) (2286799649556321035000000 : ℝ) ∧
      SweepLaw.Cut a b k (-51228550879 : ℝ) (-145333544022 : ℝ) (28021837193 : ℝ) (37437730000000 : ℝ) (17405755000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check14 : claim14 := by
  unfold claim14
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim15 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (3355432720193046826142998940479 : ℝ) (3355432720193046826142998940479 : ℝ) (3355432720193046826142998940479 : ℝ) (3234545586439377827705343175200000 : ℝ) (1606926059778495177990135212880000 : ℝ) ∧
      SweepLaw.Cut a b k (17316648402788918983593 : ℝ) (-107756299918088275818054 : ℝ) (17316648402788918983593 : ℝ) (19486613066414715290000000 : ℝ) (9251906731361046160000000 : ℝ) ∧
      SweepLaw.Cut a b k (-148930607771411712357099 : ℝ) (12910358356414947504554 : ℝ) (12910358356414947504554 : ℝ) (20674430776597057775000000 : ℝ) (9720290144309047295000000 : ℝ) ∧
      SweepLaw.Cut a b k (-131726676267 : ℝ) (-301857425017 : ℝ) (56300897636 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check15 : claim15 := by
  unfold claim15
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim16 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (86864387854850402149529344616017 : ℝ) (86864387854850402149529344616017 : ℝ) (86864387854850402149529344616017 : ℝ) (80288120185193504905777172186000000 : ℝ) (40058549716231347349050131994000000 : ℝ) ∧
      SweepLaw.Cut a b k (29650800298133881955276 : ℝ) (-167401218342482787424367 : ℝ) (29650800298133881955276 : ℝ) (33153867160674919970000000 : ℝ) (15785130700562215530000000 : ℝ) ∧
      SweepLaw.Cut a b k (-162581379802793114032143 : ℝ) (13792726420734112042296 : ℝ) (13792726420734112042296 : ℝ) (21842547591503712695000000 : ℝ) (10266092736309718970000000 : ℝ) ∧
      SweepLaw.Cut a b k (-163316337084 : ℝ) (-310586598987 : ℝ) (56558120808 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check16 : claim16 := by
  unfold claim16
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim17 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (136797363251621144150387177161613 : ℝ) (136797363251621144150387177161613 : ℝ) (136797363251621144150387177161613 : ℝ) (208946341009019325549109938742500000 : ℝ) (103234590475411360184101229412500000 : ℝ) ∧
      SweepLaw.Cut a b k (5332429073876593366267 : ℝ) (-53726061161830771556680 : ℝ) (5332429073876593366267 : ℝ) (10780774559117956630000000 : ℝ) (5126195690062612660000000 : ℝ) ∧
      SweepLaw.Cut a b k (-29881269673611997314439 : ℝ) (1502966260813459645799 : ℝ) (1502966260813459645799 : ℝ) (4074671119211808750000000 : ℝ) (1913506604434057120000000 : ℝ) ∧
      SweepLaw.Cut a b k (-188410659059 : ℝ) (-315322356937 : ℝ) (32127882012 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check17 : claim17 := by
  unfold claim17
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim18 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (141270188838408923642241793324421 : ℝ) (141270188838408923642241793324421 : ℝ) (141270188838408923642241793324421 : ℝ) (210898302394130176679366877270000000 : ℝ) (104358671111837148077844857660000000 : ℝ) ∧
      SweepLaw.Cut a b k (7796374015923030671392 : ℝ) (-85649639757995367493041 : ℝ) (7796374015923030671392 : ℝ) (15478533718530662245000000 : ℝ) (7371170380299101135000000 : ℝ) ∧
      SweepLaw.Cut a b k (-170927715180807601795418 : ℝ) (8520816491854010622651 : ℝ) (8520816491854010622651 : ℝ) (22938695103238981795000000 : ℝ) (10770478928362062815000000 : ℝ) ∧
      SweepLaw.Cut a b k (-205753082030 : ℝ) (-317543874476 : ℝ) (32256493637 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check18 : claim18 := by
  unfold claim18
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim19 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (123469087192776563204324233730369 : ℝ) (123469087192776563204324233730369 : ℝ) (123469087192776563204324233730369 : ℝ) (264052086722013976411711090075000000 : ℝ) (130748155205582195063811479830000000 : ℝ) ∧
      SweepLaw.Cut a b k (15151563070052570797599 : ℝ) (-181530303420408748087675 : ℝ) (15151563070052570797599 : ℝ) (29490696559942266140000000 : ℝ) (14068260310763925830000000 : ℝ) ∧
      SweepLaw.Cut a b k (-354764331318941819324699 : ℝ) (17541128507652058405921 : ℝ) (17541128507652058405921 : ℝ) (46888894383951390450000000 : ℝ) (22012173501998790680000000 : ℝ) ∧
      SweepLaw.Cut a b k (-223547698771 : ℝ) (-318973338777 : ℝ) (32385105184 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check19 : claim19 := by
  unfold claim19
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim20 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (4609818888649776275765289080947 : ℝ) (4609818888649776275765289080947 : ℝ) (4609818888649776275765289080947 : ℝ) (9817228921970531723125212712500000 : ℝ) (4863136443938252930613335358125000 : ℝ) ∧
      SweepLaw.Cut a b k (14668464844965860835278 : ℝ) (-191787885720583273839185 : ℝ) (14668464844965860835278 : ℝ) (27932591169215545550000000 : ℝ) (13351336751485972230000000 : ℝ) ∧
      SweepLaw.Cut a b k (-122454458399362818614571 : ℝ) (6009909906862064300741 : ℝ) (6009909906862064300741 : ℝ) (15950839148652331550000000 : ℝ) (7486875930564495060000000 : ℝ) ∧
      SweepLaw.Cut a b k (-241759110433 : ℝ) (-319575081912 : ℝ) (32513716809 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check20 : claim20 := by
  unfold claim20
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim21 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (134918015891433736713970348769281 : ℝ) (134918015891433736713970348769281 : ℝ) (134918015891433736713970348769281 : ℝ) (286094042255406673349661134222500000 : ℝ) (141766198334819848381806364162500000 : ℝ) ∧
      SweepLaw.Cut a b k (14137952327025774663645 : ℝ) (-201986741031313072522582 : ℝ) (14137952327025774663645 : ℝ) (26271792604356663790000000 : ℝ) (12586400758204999390000000 : ℝ) ∧
      SweepLaw.Cut a b k (-379595729367396704102369 : ℝ) (18506054438393816731084 : ℝ) (18506054438393816731084 : ℝ) (48764968218026239960000000 : ℝ) (22884770001358483870000000 : ℝ) ∧
      SweepLaw.Cut a b k (-260349561373 : ℝ) (-319315059568 : ℝ) (32642328434 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check21 : claim21 := by
  unfold claim21
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim22 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (281774935639664314447918536368059 : ℝ) (281774935639664314447918536368059 : ℝ) (281774935639664314447918536368059 : ℝ) (594822704269261434113049646670000000 : ℝ) (294824036517258348840942678170000000 : ℝ) ∧
      SweepLaw.Cut a b k (39421536073239105966385 : ℝ) (-589381303069067194364611 : ℝ) (39421536073239105966385 : ℝ) (71746126393369559570000000 : ℝ) (34519015672683265090000000 : ℝ) ∧
      SweepLaw.Cut a b k (-391405445514681795870841 : ℝ) (18968728575662612007155 : ℝ) (18968728575662612007155 : ℝ) (49623053208222540790000000 : ℝ) (23283095890239312510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-279279016705 : ℝ) (-318160995669 : ℝ) (32770940020 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check22 : claim22 := by
  unfold claim22
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim23 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (293715925712997044132186956379399 : ℝ) (293715925712997044132186956379399 : ℝ) (293715925712997044132186956379399 : ℝ) (617060049861398666780218957135000000 : ℝ) (305921272500287015327812145885000000 : ℝ) ∧
      SweepLaw.Cut a b k (863616193675448041317 : ℝ) (-12684998681627659519529 : ℝ) (863616193675448041317 : ℝ) (1553011004061598005000000 : ℝ) (751947780066280235000000 : ℝ) ∧
      SweepLaw.Cut a b k (-25171117843970964129125 : ℝ) (1213524422993714364579 : ℝ) (1213524422993714364579 : ℝ) (3151480490785751365000000 : ℝ) (1478384563418793710000000 : ℝ) ∧
      SweepLaw.Cut a b k (-74626312138 : ℝ) (-79020630789 : ℝ) (8224887917 : ℝ) (18718865000000 : ℝ) (8702877500000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check23 : claim23 := by
  unfold claim23
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim24 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (305385000270843301542098286634549 : ℝ) (305385000270843301542098286634549 : ℝ) (305385000270843301542098286634549 : ℝ) (638248911852746132719112148360000000 : ℝ) (316515115569162255984016256220000000 : ℝ) ∧
      SweepLaw.Cut a b k (8694176014428723645759 : ℝ) (-125196402970376165079403 : ℝ) (8694176014428723645759 : ℝ) (15452348553435364530000000 : ℝ) (7527827633004306310000000 : ℝ) ∧
      SweepLaw.Cut a b k (-206770072765642812779201 : ℝ) (9923848364694666917955 : ℝ) (9923848364694666917955 : ℝ) (25581953713134511900000000 : ℝ) (11998272941697209610000000 : ℝ) ∧
      SweepLaw.Cut a b k (-317983930591 : ℝ) (-313051320451 : ℝ) (33028163293 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check24 : claim24 := by
  unfold claim24
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim25 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (632982528561520244293030872951943 : ℝ) (632982528561520244293030872951943 : ℝ) (632982528561520244293030872951943 : ℝ) (1315424215653935506720480401280000000 : ℝ) (652569545617135002467246565070000000 : ℝ) ∧
      SweepLaw.Cut a b k (45452093479087433044382 : ℝ) (-639834835773156485290889 : ℝ) (45452093479087433044382 : ℝ) (79858196260738384570000000 : ℝ) (39137449384971983390000000 : ℝ) ∧
      SweepLaw.Cut a b k (-423761476477676874029997 : ℝ) (20261324019590701212255 : ℝ) (20261324019590701212255 : ℝ) (51840877742244507240000000 : ℝ) (24308941010863626470000000 : ℝ) ∧
      SweepLaw.Cut a b k (-337668741115 : ℝ) (-309041242929 : ℝ) (33156774817 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check25 : claim25 := by
  unfold claim25
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim26 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (653468346055868599927754937497611 : ℝ) (653468346055868599927754937497611 : ℝ) (653468346055868599927754937497611 : ℝ) (1349528953370615432327644564690000000 : ℝ) (669812376968242005162596233480000000 : ℝ) ∧
      SweepLaw.Cut a b k (47375993548940937142487 : ℝ) (-649605435036281580079038 : ℝ) (47375993548940937142487 : ℝ) (82295248205800034980000000 : ℝ) (40570306652320490410000000 : ℝ) ∧
      SweepLaw.Cut a b k (-18841465004084511969748 : ℝ) (898085942625335487777 : ℝ) (898085942625335487777 : ℝ) (2280517628408060230000000 : ℝ) (1069133555809572350000000 : ℝ) ∧
      SweepLaw.Cut a b k (-357511473057 : ℝ) (-304028448925 : ℝ) (33285386442 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check26 : claim26 := by
  unfold claim26
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim27 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (671622734886878119950154576288757 : ℝ) (671622734886878119950154576288757 : ℝ) (671622734886878119950154576288757 : ℝ) (1377463539626586561212166380360000000 : ℝ) (684121991264557585243943699380000000 : ℝ) ∧
      SweepLaw.Cut a b k (1697302757247461639012 : ℝ) (-22569179341787206753127 : ℝ) (1697302757247461639012 : ℝ) (2915026194153993910000000 : ℝ) (1445525039653910370000000 : ℝ) ∧
      SweepLaw.Cut a b k (-221135791738556863265969 : ℝ) (10515194772091040237979 : ℝ) (10515194772091040237979 : ℝ) (26497224009470202095000000 : ℝ) (12419371583111499630000000 : ℝ) ∧
      SweepLaw.Cut a b k (-377462152210 : ℝ) (-297991520169 : ℝ) (33413998090 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check27 : claim27 := by
  unfold claim27
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim28 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (9583865622070311637993 : ℝ) (130363046746300905080537 : ℝ) (9583865622070311637993 : ℝ) (18073771492956466400000000 : ℝ) (8960983911182711580000000 : ℝ) ∧
      SweepLaw.Cut a b k (343426897879531848488142489635953 : ℝ) (-343426897879531848488142489635953 : ℝ) (343426897879531848488142489635953 : ℝ) (682215128098177309501675141425000000 : ℝ) (339264074769310332945365551030000000 : ℝ) ∧
      SweepLaw.Cut a b k (-45047327333306472537246 : ℝ) (2138333283420473438943 : ℝ) (2138333283420473438943 : ℝ) (5346612327462008210000000 : ℝ) (2505383621996511170000000 : ℝ) ∧
      SweepLaw.Cut a b k (-397469162781 : ℝ) (-290911576155 : ℝ) (33542609715 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check28 : claim28 := by
  unfold claim28
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim29 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (19648155665697376886487 : ℝ) (269023696914105612091791 : ℝ) (19648155665697376886487 : ℝ) (37887881459134859640000000 : ℝ) (18721015932367066940000000 : ℝ) ∧
      SweepLaw.Cut a b k (698599209742181276646947565846241 : ℝ) (-698599209742181276646947565846241 : ℝ) (698599209742181276646947565846241 : ℝ) (1374102604084007695246603769610000000 : ℝ) (684549827276759911630169590090000000 : ℝ) ∧
      SweepLaw.Cut a b k (-457920610328445724688843 : ℝ) (21713616733043847696469 : ℝ) (21713616733043847696469 : ℝ) (53864718553864854670000000 : ℝ) (25234312408274905510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-417479379190 : ℝ) (-282772381192 : ℝ) (33671221301 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check29 : claim29 := by
  unfold claim29
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim30 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (40138269337302713977881 : ℝ) (553456823951015755033756 : ℝ) (40138269337302713977881 : ℝ) (79062985330652211910000000 : ℝ) (38942988305215072540000000 : ℝ) ∧
      SweepLaw.Cut a b k (934159757777664912110358017929581 : ℝ) (-934159757777664912110358017929581 : ℝ) (934159757777664912110358017929581 : ℝ) (1114184411960065795451835875170000000 : ℝ) (555955781227002846508290975190000000 : ℝ) ∧
      SweepLaw.Cut a b k (-77429916082723999942871 : ℝ) (3670015946815691696405 : ℝ) (3670015946815691696405 : ℝ) (9031366558004028110000000 : ℝ) (4229869614004536020000000 : ℝ) ∧
      SweepLaw.Cut a b k (-218719152556 : ℝ) (-136780222649 : ℝ) (16899916432 : ℝ) (37437730000000 : ℝ) (17405755000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check30 : claim30 := by
  unfold claim30
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim31 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (40830274104531877461438 : ℝ) (567374153895465511598949 : ℝ) (40830274104531877461438 : ℝ) (82083718141788411850000000 : ℝ) (40311765294762037820000000 : ℝ) ∧
      SweepLaw.Cut a b k (107866043196558545903938097259149 : ℝ) (-107866043196558545903938097259149 : ℝ) (107866043196558545903938097259149 : ℝ) (126864231481758086930301631480000000 : ℝ) (63389826765160247616307986570000000 : ℝ) ∧
      SweepLaw.Cut a b k (-117605051592543971950215 : ℝ) (5575418204523867984113 : ℝ) (5575418204523867984113 : ℝ) (13608679376717520400000000 : ℝ) (6371921589534188877500000 : ℝ) ∧
      SweepLaw.Cut a b k (-228645109181 : ℝ) (-131632558375 : ℝ) (16964222256 : ℝ) (37437730000000 : ℝ) (17405755000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check31 : claim31 := by
  unfold claim31
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim32 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (13784590087421384528751 : ℝ) (284518149351339202837295 : ℝ) (13784590087421384528751 : ℝ) (42383807113655377390000000 : ℝ) (20713406270224031570000000 : ℝ) ∧
      SweepLaw.Cut a b k (362705603106172604649979642466779 : ℝ) (-362705603106172604649979642466779 : ℝ) (362705603106172604649979642466779 : ℝ) (594631533525644613219625792710000000 : ℝ) (295985713490606898444808056510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-467048199629395659386919 : ℝ) (14512463738392762634436 : ℝ) (14512463738392762634436 : ℝ) (54306296630940364690000000 : ℝ) (25415499687712217460000000 : ℝ) ∧
      SweepLaw.Cut a b k (-472074794886 : ℝ) (-254827883105 : ℝ) (21713325044 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check32 : claim32 := by
  unfold claim32
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim33 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (27626348920646653095365 : ℝ) (574913857787164569585228 : ℝ) (27626348920646653095365 : ℝ) (86016044536664957510000000 : ℝ) (41982300675157579400000000 : ℝ) ∧
      SweepLaw.Cut a b k (739680892053558595184681665728373 : ℝ) (-739680892053558595184681665728373 : ℝ) (739680892053558595184681665728373 : ℝ) (1200871610425428420855173498360000000 : ℝ) (598218692049379538970915164050000000 : ℝ) ∧
      SweepLaw.Cut a b k (-469411534859403262872214 : ℝ) (14602309749245259316823 : ℝ) (14602309749245259316823 : ℝ) (54370335363383368950000000 : ℝ) (25441705877545537370000000 : ℝ) ∧
      SweepLaw.Cut a b k (-481868005781 : ℝ) (-248860947193 : ℝ) (21777630876 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check33 : claim33 := by
  unfold claim33
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim34 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (13823021151303505277297 : ℝ) (290136392140490477553269 : ℝ) (13823021151303505277297 : ℝ) (43580840236037732890000000 : ℝ) (21243700497502954840000000 : ℝ) ∧
      SweepLaw.Cut a b k (188442743486089436334731191987359 : ℝ) (-188442743486089436334731191987359 : ℝ) (188442743486089436334731191987359 : ℝ) (302860264530072365187800201215000000 : ℝ) (150998142479348396966228419240000000 : ℝ) ∧
      SweepLaw.Cut a b k (-117890063646255111550543 : ℝ) (3671927244201753428180 : ℝ) (3671927244201753428180 : ℝ) (13603567652120888430000000 : ℝ) (6364599937184594600000000 : ℝ) ∧
      SweepLaw.Cut a b k (-491602207465 : ℝ) (-242619825087 : ℝ) (21841936669 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check34 : claim34 := by
  unfold claim34
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim35 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (5525241115014259008750 : ℝ) (117016158880147519613493 : ℝ) (5525241115014259008750 : ℝ) (17639560074031424690000000 : ℝ) (8587778706381130340000000 : ℝ) ∧
      SweepLaw.Cut a b k (3198518800982607667568152257459 : ℝ) (-3198518800982607667568152257459 : ℝ) (3198518800982607667568152257459 : ℝ) (5086920055090053611149119953125000 : ℝ) (2538503950334846454498276757375000 : ℝ) ∧
      SweepLaw.Cut a b k (-236746217163371872020565 : ℝ) (7384285256604623600632 : ℝ) (7384285256604623600632 : ℝ) (27218973311617609395000000 : ℝ) (12732754383402770395000000 : ℝ) ∧
      SweepLaw.Cut a b k (-501270088715 : ℝ) (-236104308884 : ℝ) (21906242501 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check35 : claim35 := by
  unfold claim35
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim36 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (27564918271269445216305 : ℝ) (589307421702926292488026 : ℝ) (27564918271269445216305 : ℝ) (89118252510090067210000000 : ℝ) (43333832666395224780000000 : ℝ) ∧
      SweepLaw.Cut a b k (156253017489034427150016958192047 : ℝ) (-156253017489034427150016958192047 : ℝ) (156253017489034427150016958192047 : ℝ) (245804700390563223459235646134000000 : ℝ) (122782635308449938749205469702000000 : ℝ) ∧
      SweepLaw.Cut a b k (-475206478218314476239563 : ℝ) (14844805843324636790330 : ℝ) (14844805843324636790330 : ℝ) (54441220934258849930000000 : ℝ) (25462966684258707790000000 : ℝ) ∧
      SweepLaw.Cut a b k (-510864298397 : ℝ) (-229314385453 : ℝ) (21970548294 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check36 : claim36 := by
  unfold claim36
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim37 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (20377879333913390507983 : ℝ) (589051689675986805241626 : ℝ) (20377879333913390507983 : ℝ) (90046577529875870170000000 : ℝ) (43688817375287320520000000 : ℝ) ∧
      SweepLaw.Cut a b k (648210770008695980080865915985817 : ℝ) (-648210770008695980080865915985817 : ℝ) (648210770008695980080865915985817 : ℝ) (1248935668843247786391376935950000000 : ℝ) (622749650905066390980225986750000000 : ℝ) ∧
      SweepLaw.Cut a b k (-236473049647894065525501 : ℝ) (5421685418885633295979 : ℝ) (5421685418885633295979 : ℝ) (27149654911020112690000000 : ℝ) (12695055747992387310000000 : ℝ) ∧
      SweepLaw.Cut a b k (-259003583466 : ℝ) (-112020983039 : ℝ) (7931494280 : ℝ) (37437730000000 : ℝ) (17405755000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check37 : claim37 := by
  unfold claim37
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim38 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (20296703922108574051771 : ℝ) (590792357406426476403316 : ℝ) (20296703922108574051771 : ℝ) (90415027324520772350000000 : ℝ) (43841467148994874440000000 : ℝ) ∧
      SweepLaw.Cut a b k (81777391638517919653108454358049 : ℝ) (-81777391638517919653108454358049 : ℝ) (81777391638517919653108454358049 : ℝ) (156500463768102628217815598097500000 : ℝ) (78075958151090358912331494138750000 : ℝ) ∧
      SweepLaw.Cut a b k (-473660749747614974263093 : ℝ) (10872798911731968613438 : ℝ) (10872798911731968613438 : ℝ) (54285528555212888630000000 : ℝ) (25381547783891078690000000 : ℝ) ∧
      SweepLaw.Cut a b k (-522742205518 : ℝ) (-220441394330 : ℝ) (15895141507 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ)) →
      (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check38 : claim38 := by
  unfold claim38
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim39 : Prop :=
  ∀ f a b k : ℝ, (1/1600 : ℝ) ≤ f → f ≤ (1/250 : ℝ) →
    ((1/1600 : ℝ) ≤ f → f ≤ (347/512000 : ℝ) →
      (SweepLaw.Cut a b k (18876935528639014382681482259183 : ℝ) (18876935528639014382681482259183 : ℝ) (18876935528639014382681482259183 : ℝ) (37427326582919591194864861820000000 : ℝ) (18139677787156958676282416670000000 : ℝ) ∧
      SweepLaw.Cut a b k (1024648596385934553181 : ℝ) (-902857807241471262164 : ℝ) (902857807241471262164 : ℝ) (2437581434075088210000000 : ℝ) (1151588357788278050000000 : ℝ) ∧
      SweepLaw.Cut a b k (-3821668023974763435949349812669 : ℝ) (3821668023974763435949349812669 : ℝ) (3821668023974763435949349812669 : ℝ) (8923610311525658585975115577500000 : ℝ) (4277081124151178102132758525000000 : ℝ) ∧
      SweepLaw.Cut a b k (-583391347479326764453639315363 : ℝ) (-583391347479326764453639315363 : ℝ) (583391347479326764453639315363 : ℝ) (1759693988075314379366204195000000 : ℝ) (836822300819784530739109000000000 : ℝ))) →
    ((347/512000 : ℝ) ≤ f → f ≤ (187/256000 : ℝ) →
      (SweepLaw.Cut a b k (6351365974819215676518560748161 : ℝ) (6351365974819215676518560748161 : ℝ) (6351365974819215676518560748161 : ℝ) (13232270470816900856864733161500000 : ℝ) (6360666862940224885046964149000000 : ℝ) ∧
      SweepLaw.Cut a b k (606115161410660753521 : ℝ) (-550090612688829883032 : ℝ) (550090612688829883032 : ℝ) (1497353101684742185000000 : ℝ) (704348619434645590000000 : ℝ) ∧
      SweepLaw.Cut a b k (-273882672047117085130386566447 : ℝ) (273882672047117085130386566447 : ℝ) (273882672047117085130386566447 : ℝ) (668715711862252539054031190375000 : ℝ) (319120194903666476475841153500000 : ℝ) ∧
      SweepLaw.Cut a b k (-19823184040780185558002522698823 : ℝ) (-19823184040780185558002522698823 : ℝ) (19823184040780185558002522698823 : ℝ) (59244003677086460568954744305000000 : ℝ) (28038558184584479063078751860000000 : ℝ))) →
    ((187/256000 : ℝ) ≤ f → f ≤ (107/128000 : ℝ) →
      (SweepLaw.Cut a b k (8337270897015340479541493814079 : ℝ) (8337270897015340479541493814079 : ℝ) (8337270897015340479541493814079 : ℝ) (8311581732109183153105272137625000 : ℝ) (4085370932911019657466993911750000 : ℝ) ∧
      SweepLaw.Cut a b k (82942188598547008788893912312229 : ℝ) (-82942188598547008788893912312229 : ℝ) (82942188598547008788893912312229 : ℝ) (111378017880304578569984988530000000 : ℝ) (53141998354280175628955495360000000 : ℝ) ∧
      SweepLaw.Cut a b k (-20184028843097548600462 : ℝ) (6484485441217534283601 : ℝ) (6484485441217534283601 : ℝ) (12045847567038216870000000 : ℝ) (5798074833344888630000000 : ℝ) ∧
      SweepLaw.Cut a b k (-61237192752939685024771433272119 : ℝ) (-61237192752939685024771433272119 : ℝ) (61237192752939685024771433272119 : ℝ) (96335059320662901911154867445000000 : ℝ) (46052307879441200408551031215000000 : ℝ))) →
    ((107/128000 : ℝ) ≤ f → f ≤ (241/256000 : ℝ) →
      (SweepLaw.Cut a b k (292263139197766343027884771350639 : ℝ) (292263139197766343027884771350639 : ℝ) (292263139197766343027884771350639 : ℝ) (304345929430946789915419016545000000 : ℝ) (147024337659720731704733357840000000 : ℝ) ∧
      SweepLaw.Cut a b k (86087184650659202912528079990549 : ℝ) (-86087184650659202912528079990549 : ℝ) (86087184650659202912528079990549 : ℝ) (116735256880785244781552584565000000 : ℝ) (55292144408827184566589868560000000 : ℝ) ∧
      SweepLaw.Cut a b k (-23487539523711336158441 : ℝ) (6524893466335501728681 : ℝ) (6524893466335501728681 : ℝ) (12516642531526351790000000 : ℝ) (5990563758463314430000000 : ℝ) ∧
      SweepLaw.Cut a b k (-17203012585629611290751409660421 : ℝ) (-17203012585629611290751409660421 : ℝ) (17203012585629611290751409660421 : ℝ) (26572690075974918081889176985000000 : ℝ) (12597618972475312711313216385000000 : ℝ))) →
    ((241/256000 : ℝ) ≤ f → f ≤ (67/64000 : ℝ) →
      (SweepLaw.Cut a b k (838430252459128682571394066228717 : ℝ) (838430252459128682571394066228717 : ℝ) (838430252459128682571394066228717 : ℝ) (920280225113706300475232343000000000 : ℝ) (440931785037645176513972740070000000 : ℝ) ∧
      SweepLaw.Cut a b k (726618614059016522756655860343629 : ℝ) (-726618614059016522756655860343629 : ℝ) (726618614059016522756655860343629 : ℝ) (994487444650598619619789336060000000 : ℝ) (468510091352053328397157556810000000 : ℝ) ∧
      SweepLaw.Cut a b k (-26871963565827513062638925276307 : ℝ) (26871963565827513062638925276307 : ℝ) (26871963565827513062638925276307 : ℝ) (36760651414143742076273526250000000 : ℝ) (17525666049736748213768080040000000 : ℝ) ∧
      SweepLaw.Cut a b k (-318903652912767787158538588449527 : ℝ) (-318903652912767787158538588449527 : ℝ) (318903652912767787158538588449527 : ℝ) (486799602949318158309020278130000000 : ℝ) (229473844711435820071407295000000000 : ℝ))) →
    ((67/64000 : ℝ) ≤ f → f ≤ (161/128000 : ℝ) →
      (SweepLaw.Cut a b k (966327200397740873853899150520091 : ℝ) (966327200397740873853899150520091 : ℝ) (966327200397740873853899150520091 : ℝ) (493017346128530920437260506200000000 : ℝ) (240459746007174259097707535330000000 : ℝ) ∧
      SweepLaw.Cut a b k (12647712013345929469149362152813 : ℝ) (-12647712013345929469149362152813 : ℝ) (12647712013345929469149362152813 : ℝ) (7892057610710885109365014154375000 : ℝ) (3816401294584836441998666206562500 : ℝ) ∧
      SweepLaw.Cut a b k (-8847416008028308241008 : ℝ) (3130489465291703206293 : ℝ) (3130489465291703206293 : ℝ) (3048894281277044780000000 : ℝ) (1461457263472217010000000 : ℝ) ∧
      SweepLaw.Cut a b k (-105053486898627938223537741204107 : ℝ) (-105053486898627938223537741204107 : ℝ) (105053486898627938223537741204107 : ℝ) (82056685122026974015203438711000000 : ℝ) (38998982076667309782357106891000000 : ℝ))) →
    ((161/128000 : ℝ) ≤ f → f ≤ (47/32000 : ℝ) →
      (SweepLaw.Cut a b k (1014586015375427469931012026201451 : ℝ) (1014586015375427469931012026201451 : ℝ) (1014586015375427469931012026201451 : ℝ) (536131096466354990841426303170000000 : ℝ) (258677462252862444044398005780000000 : ℝ) ∧
      SweepLaw.Cut a b k (2402134613847319857992501236275833 : ℝ) (-2402134613847319857992501236275833 : ℝ) (2402134613847319857992501236275833 : ℝ) (1500347821452996542927337667610000000 : ℝ) (721173138669816236670641645320000000 : ℝ) ∧
      SweepLaw.Cut a b k (-23859009074915929992273 : ℝ) (6604892170220759899790 : ℝ) (6604892170220759899790 : ℝ) (6619544288944260061250000 : ℝ) (3156324228136745263750000 : ℝ) ∧
      SweepLaw.Cut a b k (-1696511806168351304377785528118849 : ℝ) (-1696511806168351304377785528118849 : ℝ) (1696511806168351304377785528118849 : ℝ) (1303969788821886256908149515610000000 : ℝ) (614708824599712827942138066700000000 : ℝ))) →
    ((47/32000 : ℝ) ≤ f → f ≤ (43/25600 : ℝ) →
      (SweepLaw.Cut a b k (575149653163930003724300320163193 : ℝ) (575149653163930003724300320163193 : ℝ) (575149653163930003724300320163193 : ℝ) (318702805707036030092857978200000000 : ℝ) (153667724453990908345943695930000000 : ℝ) ∧
      SweepLaw.Cut a b k (75735468800293368960653439902211 : ℝ) (-75735468800293368960653439902211 : ℝ) (75735468800293368960653439902211 : ℝ) (52549023224486096317544542650000000 : ℝ) (24905648179797869675264524040000000 : ℝ) ∧
      SweepLaw.Cut a b k (-532146054353512968476103 : ℝ) (115767660246650068894671 : ℝ) (115767660246650068894671 : ℝ) (118514863672576368420000000 : ℝ) (56293365414714278870000000 : ℝ) ∧
      SweepLaw.Cut a b k (-743076433460694994439831717658089 : ℝ) (-743076433460694994439831717658089 : ℝ) (743076433460694994439831717658089 : ℝ) (568889529489664124781841317000000000 : ℝ) (266602633383782751375345863030000000 : ℝ))) →
    ((43/25600 : ℝ) ≤ f → f ≤ (121/64000 : ℝ) →
      (SweepLaw.Cut a b k (746873684207179734432833724049089 : ℝ) (746873684207179734432833724049089 : ℝ) (746873684207179734432833724049089 : ℝ) (420510677509923760966646938520000000 : ℝ) (203443517679817395649701715080000000 : ℝ) ∧
      SweepLaw.Cut a b k (211959767197097346929379854144173 : ℝ) (-211959767197097346929379854144173 : ℝ) (211959767197097346929379854144173 : ℝ) (145376769944536208341640758140000000 : ℝ) (68176511051596715418321070790000000 : ℝ) ∧
      SweepLaw.Cut a b k (-43563201510524304307807 : ℝ) (7941869034225052760566 : ℝ) (7941869034225052760566 : ℝ) (8151338441794493510000000 : ℝ) (3858962845160987530000000 : ℝ) ∧
      SweepLaw.Cut a b k (-36185915613465528607617 : ℝ) (-38492828073001889351237 : ℝ) (36185915613465528607617 : ℝ) (27787451713336935200000000 : ℝ) (12961254880286294690000000 : ℝ))) →
    ((121/64000 : ℝ) ≤ f → f ≤ (269/128000 : ℝ) →
      (SweepLaw.Cut a b k (854660815017654438764757253579371 : ℝ) (854660815017654438764757253579371 : ℝ) (854660815017654438764757253579371 : ℝ) (470490117482449964502780833205000000 : ℝ) (229214654184380526205289215505000000 : ℝ) ∧
      SweepLaw.Cut a b k (13590211160088352939439 : ℝ) (-16960865016017413671438 : ℝ) (13590211160088352939439 : ℝ) (9152749189764528205000000 : ℝ) (4290912398943730165000000 : ℝ) ∧
      SweepLaw.Cut a b k (-60269723866452809362777 : ℝ) (10565166210439458521244 : ℝ) (10565166210439458521244 : ℝ) (10397336906873027465000000 : ℝ) (4914370411560583080000000 : ℝ) ∧
      SweepLaw.Cut a b k (-20732221959932200437914 : ℝ) (-28890743627980838493657 : ℝ) (20732221959932200437914 : ℝ) (15682579520988700735000000 : ℝ) (7310656152905333410000000 : ℝ))) →
    ((269/128000 : ℝ) ≤ f → f ≤ (37/16000 : ℝ) →
      (SweepLaw.Cut a b k (327751402319821077708642921403201 : ℝ) (327751402319821077708642921403201 : ℝ) (327751402319821077708642921403201 : ℝ) (196827863492935165322855873005000000 : ℝ) (96989417503946422910735377395000000 : ℝ) ∧
      SweepLaw.Cut a b k (3477968336830828061813 : ℝ) (-5555432390736812379563 : ℝ) (3477968336830828061813 : ℝ) (2279360683632564800000000 : ℝ) (1071467178738966592500000 : ℝ) ∧
      SweepLaw.Cut a b k (-10079633181705230970355 : ℝ) (1687015860477320380549 : ℝ) (1687015860477320380549 : ℝ) (1607107604197913515000000 : ℝ) (758677642240193693750000 : ℝ) ∧
      SweepLaw.Cut a b k (-5731875116224612958703 : ℝ) (-10011329191174871635391 : ℝ) (5731875116224612958703 : ℝ) (4271762781966501610000000 : ℝ) (1990155540777324857500000 : ℝ))) →
    ((37/16000 : ℝ) ≤ f → f ≤ (323/128000 : ℝ) →
      (SweepLaw.Cut a b k (707824246531344898916118947000199 : ℝ) (707824246531344898916118947000199 : ℝ) (707824246531344898916118947000199 : ℝ) (410325754323264369643181184690000000 : ℝ) (203961437623287077487100708240000000 : ℝ) ∧
      SweepLaw.Cut a b k (28638137902539262938641 : ℝ) (-57911037188692755394161 : ℝ) (28638137902539262938641 : ℝ) (18079424069345002610000000 : ℝ) (8532888162038658140000000 : ℝ) ∧
      SweepLaw.Cut a b k (-208697609835111199113095 : ℝ) (33306095097531874412286 : ℝ) (33306095097531874412286 : ℝ) (30889108911631719620000000 : ℝ) (14567466703393123890000000 : ℝ) ∧
      SweepLaw.Cut a b k (-49084080923332845706686 : ℝ) (-103642773387924388678877 : ℝ) (49084080923332845706686 : ℝ) (36019686939907075430000000 : ℝ) (16770321963808787240000000 : ℝ))) →
    ((323/128000 : ℝ) ≤ f → f ≤ (673/256000 : ℝ) →
      (SweepLaw.Cut a b k (787112242242668265166022869032397 : ℝ) (787112242242668265166022869032397 : ℝ) (787112242242668265166022869032397 : ℝ) (857858702785151744466968150990000000 : ℝ) (420269116830180565035484185270000000 : ℝ) ∧
      SweepLaw.Cut a b k (15652284245665179495334 : ℝ) (-72459497319880397864125 : ℝ) (15652284245665179495334 : ℝ) (19071853443158684430000000 : ℝ) (8976307845114933340000000 : ℝ) ∧
      SweepLaw.Cut a b k (-72342220719324512599898 : ℝ) (6798166836440864267301 : ℝ) (6798166836440864267301 : ℝ) (11257170312986216620000000 : ℝ) (5297760281832184890000000 : ℝ) ∧
      SweepLaw.Cut a b k (-26817185325222866432459 : ℝ) (-126207507064686066312508 : ℝ) (26817185325222866432459 : ℝ) (36198752544452630930000000 : ℝ) (16830870457569969650000000 : ℝ))) →
    ((673/256000 : ℝ) ≤ f → f ≤ (7/2560 : ℝ) →
      (SweepLaw.Cut a b k (200491142457123141831025132485467 : ℝ) (200491142457123141831025132485467 : ℝ) (200491142457123141831025132485467 : ℝ) (210399919412981430960297571200000000 : ℝ) (103541666185011052307097968110000000 : ℝ) ∧
      SweepLaw.Cut a b k (1343203013344735119551 : ℝ) (-6858620095465866276170 : ℝ) (1343203013344735119551 : ℝ) (1595227869630073520000000 : ℝ) (752852987529277615000000 : ℝ) ∧
      SweepLaw.Cut a b k (-60848676656147411049255 : ℝ) (5551937810267733718449 : ℝ) (5551937810267733718449 : ℝ) (9090739072699755700000000 : ℝ) (4276846616115416485000000 : ℝ) ∧
      SweepLaw.Cut a b k (-37834265391 : ℝ) (-138676427967 : ℝ) (27893225607 : ℝ) (37437730000000 : ℝ) (17405755000000 : ℝ))) →
    ((7/2560 : ℝ) ≤ f → f ≤ (727/256000 : ℝ) →
      (SweepLaw.Cut a b k (51118005314050379267307944633449 : ℝ) (51118005314050379267307944633449 : ℝ) (51118005314050379267307944633449 : ℝ) (51457586830261631334714941603125000 : ℝ) (25443900663081457818932432335625000 : ℝ) ∧
      SweepLaw.Cut a b k (4168951642030023864997 : ℝ) (-23515328492714920745814 : ℝ) (4168951642030023864997 : ℝ) (4821021424755095210000000 : ℝ) (2281895716164986675000000 : ℝ) ∧
      SweepLaw.Cut a b k (-33808304949853027568463 : ℝ) (3002779368510173297191 : ℝ) (3002779368510173297191 : ℝ) (4862304539312806997500000 : ℝ) (2286799649556321035000000 : ℝ) ∧
      SweepLaw.Cut a b k (-51228550879 : ℝ) (-145333544022 : ℝ) (28021837193 : ℝ) (37437730000000 : ℝ) (17405755000000 : ℝ))) →
    ((727/256000 : ℝ) ≤ f → f ≤ (377/128000 : ℝ) →
      (SweepLaw.Cut a b k (3355432720193046826142998940479 : ℝ) (3355432720193046826142998940479 : ℝ) (3355432720193046826142998940479 : ℝ) (3234545586439377827705343175200000 : ℝ) (1606926059778495177990135212880000 : ℝ) ∧
      SweepLaw.Cut a b k (17316648402788918983593 : ℝ) (-107756299918088275818054 : ℝ) (17316648402788918983593 : ℝ) (19486613066414715290000000 : ℝ) (9251906731361046160000000 : ℝ) ∧
      SweepLaw.Cut a b k (-148930607771411712357099 : ℝ) (12910358356414947504554 : ℝ) (12910358356414947504554 : ℝ) (20674430776597057775000000 : ℝ) (9720290144309047295000000 : ℝ) ∧
      SweepLaw.Cut a b k (-131726676267 : ℝ) (-301857425017 : ℝ) (56300897636 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ))) →
    ((377/128000 : ℝ) ≤ f → f ≤ (781/256000 : ℝ) →
      (SweepLaw.Cut a b k (86864387854850402149529344616017 : ℝ) (86864387854850402149529344616017 : ℝ) (86864387854850402149529344616017 : ℝ) (80288120185193504905777172186000000 : ℝ) (40058549716231347349050131994000000 : ℝ) ∧
      SweepLaw.Cut a b k (29650800298133881955276 : ℝ) (-167401218342482787424367 : ℝ) (29650800298133881955276 : ℝ) (33153867160674919970000000 : ℝ) (15785130700562215530000000 : ℝ) ∧
      SweepLaw.Cut a b k (-162581379802793114032143 : ℝ) (13792726420734112042296 : ℝ) (13792726420734112042296 : ℝ) (21842547591503712695000000 : ℝ) (10266092736309718970000000 : ℝ) ∧
      SweepLaw.Cut a b k (-163316337084 : ℝ) (-310586598987 : ℝ) (56558120808 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ))) →
    ((781/256000 : ℝ) ≤ f → f ≤ (1589/512000 : ℝ) →
      (SweepLaw.Cut a b k (136797363251621144150387177161613 : ℝ) (136797363251621144150387177161613 : ℝ) (136797363251621144150387177161613 : ℝ) (208946341009019325549109938742500000 : ℝ) (103234590475411360184101229412500000 : ℝ) ∧
      SweepLaw.Cut a b k (5332429073876593366267 : ℝ) (-53726061161830771556680 : ℝ) (5332429073876593366267 : ℝ) (10780774559117956630000000 : ℝ) (5126195690062612660000000 : ℝ) ∧
      SweepLaw.Cut a b k (-29881269673611997314439 : ℝ) (1502966260813459645799 : ℝ) (1502966260813459645799 : ℝ) (4074671119211808750000000 : ℝ) (1913506604434057120000000 : ℝ) ∧
      SweepLaw.Cut a b k (-188410659059 : ℝ) (-315322356937 : ℝ) (32127882012 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ))) →
    ((1589/512000 : ℝ) ≤ f → f ≤ (101/32000 : ℝ) →
      (SweepLaw.Cut a b k (141270188838408923642241793324421 : ℝ) (141270188838408923642241793324421 : ℝ) (141270188838408923642241793324421 : ℝ) (210898302394130176679366877270000000 : ℝ) (104358671111837148077844857660000000 : ℝ) ∧
      SweepLaw.Cut a b k (7796374015923030671392 : ℝ) (-85649639757995367493041 : ℝ) (7796374015923030671392 : ℝ) (15478533718530662245000000 : ℝ) (7371170380299101135000000 : ℝ) ∧
      SweepLaw.Cut a b k (-170927715180807601795418 : ℝ) (8520816491854010622651 : ℝ) (8520816491854010622651 : ℝ) (22938695103238981795000000 : ℝ) (10770478928362062815000000 : ℝ) ∧
      SweepLaw.Cut a b k (-205753082030 : ℝ) (-317543874476 : ℝ) (32256493637 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ))) →
    ((101/32000 : ℝ) ≤ f → f ≤ (1643/512000 : ℝ) →
      (SweepLaw.Cut a b k (123469087192776563204324233730369 : ℝ) (123469087192776563204324233730369 : ℝ) (123469087192776563204324233730369 : ℝ) (264052086722013976411711090075000000 : ℝ) (130748155205582195063811479830000000 : ℝ) ∧
      SweepLaw.Cut a b k (15151563070052570797599 : ℝ) (-181530303420408748087675 : ℝ) (15151563070052570797599 : ℝ) (29490696559942266140000000 : ℝ) (14068260310763925830000000 : ℝ) ∧
      SweepLaw.Cut a b k (-354764331318941819324699 : ℝ) (17541128507652058405921 : ℝ) (17541128507652058405921 : ℝ) (46888894383951390450000000 : ℝ) (22012173501998790680000000 : ℝ) ∧
      SweepLaw.Cut a b k (-223547698771 : ℝ) (-318973338777 : ℝ) (32385105184 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ))) →
    ((1643/512000 : ℝ) ≤ f → f ≤ (167/51200 : ℝ) →
      (SweepLaw.Cut a b k (4609818888649776275765289080947 : ℝ) (4609818888649776275765289080947 : ℝ) (4609818888649776275765289080947 : ℝ) (9817228921970531723125212712500000 : ℝ) (4863136443938252930613335358125000 : ℝ) ∧
      SweepLaw.Cut a b k (14668464844965860835278 : ℝ) (-191787885720583273839185 : ℝ) (14668464844965860835278 : ℝ) (27932591169215545550000000 : ℝ) (13351336751485972230000000 : ℝ) ∧
      SweepLaw.Cut a b k (-122454458399362818614571 : ℝ) (6009909906862064300741 : ℝ) (6009909906862064300741 : ℝ) (15950839148652331550000000 : ℝ) (7486875930564495060000000 : ℝ) ∧
      SweepLaw.Cut a b k (-241759110433 : ℝ) (-319575081912 : ℝ) (32513716809 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ))) →
    ((167/51200 : ℝ) ≤ f → f ≤ (1697/512000 : ℝ) →
      (SweepLaw.Cut a b k (134918015891433736713970348769281 : ℝ) (134918015891433736713970348769281 : ℝ) (134918015891433736713970348769281 : ℝ) (286094042255406673349661134222500000 : ℝ) (141766198334819848381806364162500000 : ℝ) ∧
      SweepLaw.Cut a b k (14137952327025774663645 : ℝ) (-201986741031313072522582 : ℝ) (14137952327025774663645 : ℝ) (26271792604356663790000000 : ℝ) (12586400758204999390000000 : ℝ) ∧
      SweepLaw.Cut a b k (-379595729367396704102369 : ℝ) (18506054438393816731084 : ℝ) (18506054438393816731084 : ℝ) (48764968218026239960000000 : ℝ) (22884770001358483870000000 : ℝ) ∧
      SweepLaw.Cut a b k (-260349561373 : ℝ) (-319315059568 : ℝ) (32642328434 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ))) →
    ((1697/512000 : ℝ) ≤ f → f ≤ (431/128000 : ℝ) →
      (SweepLaw.Cut a b k (281774935639664314447918536368059 : ℝ) (281774935639664314447918536368059 : ℝ) (281774935639664314447918536368059 : ℝ) (594822704269261434113049646670000000 : ℝ) (294824036517258348840942678170000000 : ℝ) ∧
      SweepLaw.Cut a b k (39421536073239105966385 : ℝ) (-589381303069067194364611 : ℝ) (39421536073239105966385 : ℝ) (71746126393369559570000000 : ℝ) (34519015672683265090000000 : ℝ) ∧
      SweepLaw.Cut a b k (-391405445514681795870841 : ℝ) (18968728575662612007155 : ℝ) (18968728575662612007155 : ℝ) (49623053208222540790000000 : ℝ) (23283095890239312510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-279279016705 : ℝ) (-318160995669 : ℝ) (32770940020 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ))) →
    ((431/128000 : ℝ) ≤ f → f ≤ (1751/512000 : ℝ) →
      (SweepLaw.Cut a b k (293715925712997044132186956379399 : ℝ) (293715925712997044132186956379399 : ℝ) (293715925712997044132186956379399 : ℝ) (617060049861398666780218957135000000 : ℝ) (305921272500287015327812145885000000 : ℝ) ∧
      SweepLaw.Cut a b k (863616193675448041317 : ℝ) (-12684998681627659519529 : ℝ) (863616193675448041317 : ℝ) (1553011004061598005000000 : ℝ) (751947780066280235000000 : ℝ) ∧
      SweepLaw.Cut a b k (-25171117843970964129125 : ℝ) (1213524422993714364579 : ℝ) (1213524422993714364579 : ℝ) (3151480490785751365000000 : ℝ) (1478384563418793710000000 : ℝ) ∧
      SweepLaw.Cut a b k (-74626312138 : ℝ) (-79020630789 : ℝ) (8224887917 : ℝ) (18718865000000 : ℝ) (8702877500000 : ℝ))) →
    ((1751/512000 : ℝ) ≤ f → f ≤ (889/256000 : ℝ) →
      (SweepLaw.Cut a b k (305385000270843301542098286634549 : ℝ) (305385000270843301542098286634549 : ℝ) (305385000270843301542098286634549 : ℝ) (638248911852746132719112148360000000 : ℝ) (316515115569162255984016256220000000 : ℝ) ∧
      SweepLaw.Cut a b k (8694176014428723645759 : ℝ) (-125196402970376165079403 : ℝ) (8694176014428723645759 : ℝ) (15452348553435364530000000 : ℝ) (7527827633004306310000000 : ℝ) ∧
      SweepLaw.Cut a b k (-206770072765642812779201 : ℝ) (9923848364694666917955 : ℝ) (9923848364694666917955 : ℝ) (25581953713134511900000000 : ℝ) (11998272941697209610000000 : ℝ) ∧
      SweepLaw.Cut a b k (-317983930591 : ℝ) (-313051320451 : ℝ) (33028163293 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ))) →
    ((889/256000 : ℝ) ≤ f → f ≤ (361/102400 : ℝ) →
      (SweepLaw.Cut a b k (632982528561520244293030872951943 : ℝ) (632982528561520244293030872951943 : ℝ) (632982528561520244293030872951943 : ℝ) (1315424215653935506720480401280000000 : ℝ) (652569545617135002467246565070000000 : ℝ) ∧
      SweepLaw.Cut a b k (45452093479087433044382 : ℝ) (-639834835773156485290889 : ℝ) (45452093479087433044382 : ℝ) (79858196260738384570000000 : ℝ) (39137449384971983390000000 : ℝ) ∧
      SweepLaw.Cut a b k (-423761476477676874029997 : ℝ) (20261324019590701212255 : ℝ) (20261324019590701212255 : ℝ) (51840877742244507240000000 : ℝ) (24308941010863626470000000 : ℝ) ∧
      SweepLaw.Cut a b k (-337668741115 : ℝ) (-309041242929 : ℝ) (33156774817 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ))) →
    ((361/102400 : ℝ) ≤ f → f ≤ (229/64000 : ℝ) →
      (SweepLaw.Cut a b k (653468346055868599927754937497611 : ℝ) (653468346055868599927754937497611 : ℝ) (653468346055868599927754937497611 : ℝ) (1349528953370615432327644564690000000 : ℝ) (669812376968242005162596233480000000 : ℝ) ∧
      SweepLaw.Cut a b k (47375993548940937142487 : ℝ) (-649605435036281580079038 : ℝ) (47375993548940937142487 : ℝ) (82295248205800034980000000 : ℝ) (40570306652320490410000000 : ℝ) ∧
      SweepLaw.Cut a b k (-18841465004084511969748 : ℝ) (898085942625335487777 : ℝ) (898085942625335487777 : ℝ) (2280517628408060230000000 : ℝ) (1069133555809572350000000 : ℝ) ∧
      SweepLaw.Cut a b k (-357511473057 : ℝ) (-304028448925 : ℝ) (33285386442 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ))) →
    ((229/64000 : ℝ) ≤ f → f ≤ (1859/512000 : ℝ) →
      (SweepLaw.Cut a b k (671622734886878119950154576288757 : ℝ) (671622734886878119950154576288757 : ℝ) (671622734886878119950154576288757 : ℝ) (1377463539626586561212166380360000000 : ℝ) (684121991264557585243943699380000000 : ℝ) ∧
      SweepLaw.Cut a b k (1697302757247461639012 : ℝ) (-22569179341787206753127 : ℝ) (1697302757247461639012 : ℝ) (2915026194153993910000000 : ℝ) (1445525039653910370000000 : ℝ) ∧
      SweepLaw.Cut a b k (-221135791738556863265969 : ℝ) (10515194772091040237979 : ℝ) (10515194772091040237979 : ℝ) (26497224009470202095000000 : ℝ) (12419371583111499630000000 : ℝ) ∧
      SweepLaw.Cut a b k (-377462152210 : ℝ) (-297991520169 : ℝ) (33413998090 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ))) →
    ((1859/512000 : ℝ) ≤ f → f ≤ (943/256000 : ℝ) →
      (SweepLaw.Cut a b k (9583865622070311637993 : ℝ) (130363046746300905080537 : ℝ) (9583865622070311637993 : ℝ) (18073771492956466400000000 : ℝ) (8960983911182711580000000 : ℝ) ∧
      SweepLaw.Cut a b k (343426897879531848488142489635953 : ℝ) (-343426897879531848488142489635953 : ℝ) (343426897879531848488142489635953 : ℝ) (682215128098177309501675141425000000 : ℝ) (339264074769310332945365551030000000 : ℝ) ∧
      SweepLaw.Cut a b k (-45047327333306472537246 : ℝ) (2138333283420473438943 : ℝ) (2138333283420473438943 : ℝ) (5346612327462008210000000 : ℝ) (2505383621996511170000000 : ℝ) ∧
      SweepLaw.Cut a b k (-397469162781 : ℝ) (-290911576155 : ℝ) (33542609715 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ))) →
    ((943/256000 : ℝ) ≤ f → f ≤ (1913/512000 : ℝ) →
      (SweepLaw.Cut a b k (19648155665697376886487 : ℝ) (269023696914105612091791 : ℝ) (19648155665697376886487 : ℝ) (37887881459134859640000000 : ℝ) (18721015932367066940000000 : ℝ) ∧
      SweepLaw.Cut a b k (698599209742181276646947565846241 : ℝ) (-698599209742181276646947565846241 : ℝ) (698599209742181276646947565846241 : ℝ) (1374102604084007695246603769610000000 : ℝ) (684549827276759911630169590090000000 : ℝ) ∧
      SweepLaw.Cut a b k (-457920610328445724688843 : ℝ) (21713616733043847696469 : ℝ) (21713616733043847696469 : ℝ) (53864718553864854670000000 : ℝ) (25234312408274905510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-417479379190 : ℝ) (-282772381192 : ℝ) (33671221301 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ))) →
    ((1913/512000 : ℝ) ≤ f → f ≤ (97/25600 : ℝ) →
      (SweepLaw.Cut a b k (40138269337302713977881 : ℝ) (553456823951015755033756 : ℝ) (40138269337302713977881 : ℝ) (79062985330652211910000000 : ℝ) (38942988305215072540000000 : ℝ) ∧
      SweepLaw.Cut a b k (934159757777664912110358017929581 : ℝ) (-934159757777664912110358017929581 : ℝ) (934159757777664912110358017929581 : ℝ) (1114184411960065795451835875170000000 : ℝ) (555955781227002846508290975190000000 : ℝ) ∧
      SweepLaw.Cut a b k (-77429916082723999942871 : ℝ) (3670015946815691696405 : ℝ) (3670015946815691696405 : ℝ) (9031366558004028110000000 : ℝ) (4229869614004536020000000 : ℝ) ∧
      SweepLaw.Cut a b k (-218719152556 : ℝ) (-136780222649 : ℝ) (16899916432 : ℝ) (37437730000000 : ℝ) (17405755000000 : ℝ))) →
    ((97/25600 : ℝ) ≤ f → f ≤ (1967/512000 : ℝ) →
      (SweepLaw.Cut a b k (40830274104531877461438 : ℝ) (567374153895465511598949 : ℝ) (40830274104531877461438 : ℝ) (82083718141788411850000000 : ℝ) (40311765294762037820000000 : ℝ) ∧
      SweepLaw.Cut a b k (107866043196558545903938097259149 : ℝ) (-107866043196558545903938097259149 : ℝ) (107866043196558545903938097259149 : ℝ) (126864231481758086930301631480000000 : ℝ) (63389826765160247616307986570000000 : ℝ) ∧
      SweepLaw.Cut a b k (-117605051592543971950215 : ℝ) (5575418204523867984113 : ℝ) (5575418204523867984113 : ℝ) (13608679376717520400000000 : ℝ) (6371921589534188877500000 : ℝ) ∧
      SweepLaw.Cut a b k (-228645109181 : ℝ) (-131632558375 : ℝ) (16964222256 : ℝ) (37437730000000 : ℝ) (17405755000000 : ℝ))) →
    ((1967/512000 : ℝ) ≤ f → f ≤ (3961/1024000 : ℝ) →
      (SweepLaw.Cut a b k (13784590087421384528751 : ℝ) (284518149351339202837295 : ℝ) (13784590087421384528751 : ℝ) (42383807113655377390000000 : ℝ) (20713406270224031570000000 : ℝ) ∧
      SweepLaw.Cut a b k (362705603106172604649979642466779 : ℝ) (-362705603106172604649979642466779 : ℝ) (362705603106172604649979642466779 : ℝ) (594631533525644613219625792710000000 : ℝ) (295985713490606898444808056510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-467048199629395659386919 : ℝ) (14512463738392762634436 : ℝ) (14512463738392762634436 : ℝ) (54306296630940364690000000 : ℝ) (25415499687712217460000000 : ℝ) ∧
      SweepLaw.Cut a b k (-472074794886 : ℝ) (-254827883105 : ℝ) (21713325044 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ))) →
    ((3961/1024000 : ℝ) ≤ f → f ≤ (997/256000 : ℝ) →
      (SweepLaw.Cut a b k (27626348920646653095365 : ℝ) (574913857787164569585228 : ℝ) (27626348920646653095365 : ℝ) (86016044536664957510000000 : ℝ) (41982300675157579400000000 : ℝ) ∧
      SweepLaw.Cut a b k (739680892053558595184681665728373 : ℝ) (-739680892053558595184681665728373 : ℝ) (739680892053558595184681665728373 : ℝ) (1200871610425428420855173498360000000 : ℝ) (598218692049379538970915164050000000 : ℝ) ∧
      SweepLaw.Cut a b k (-469411534859403262872214 : ℝ) (14602309749245259316823 : ℝ) (14602309749245259316823 : ℝ) (54370335363383368950000000 : ℝ) (25441705877545537370000000 : ℝ) ∧
      SweepLaw.Cut a b k (-481868005781 : ℝ) (-248860947193 : ℝ) (21777630876 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ))) →
    ((997/256000 : ℝ) ≤ f → f ≤ (803/204800 : ℝ) →
      (SweepLaw.Cut a b k (13823021151303505277297 : ℝ) (290136392140490477553269 : ℝ) (13823021151303505277297 : ℝ) (43580840236037732890000000 : ℝ) (21243700497502954840000000 : ℝ) ∧
      SweepLaw.Cut a b k (188442743486089436334731191987359 : ℝ) (-188442743486089436334731191987359 : ℝ) (188442743486089436334731191987359 : ℝ) (302860264530072365187800201215000000 : ℝ) (150998142479348396966228419240000000 : ℝ) ∧
      SweepLaw.Cut a b k (-117890063646255111550543 : ℝ) (3671927244201753428180 : ℝ) (3671927244201753428180 : ℝ) (13603567652120888430000000 : ℝ) (6364599937184594600000000 : ℝ) ∧
      SweepLaw.Cut a b k (-491602207465 : ℝ) (-242619825087 : ℝ) (21841936669 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ))) →
    ((803/204800 : ℝ) ≤ f → f ≤ (2021/512000 : ℝ) →
      (SweepLaw.Cut a b k (5525241115014259008750 : ℝ) (117016158880147519613493 : ℝ) (5525241115014259008750 : ℝ) (17639560074031424690000000 : ℝ) (8587778706381130340000000 : ℝ) ∧
      SweepLaw.Cut a b k (3198518800982607667568152257459 : ℝ) (-3198518800982607667568152257459 : ℝ) (3198518800982607667568152257459 : ℝ) (5086920055090053611149119953125000 : ℝ) (2538503950334846454498276757375000 : ℝ) ∧
      SweepLaw.Cut a b k (-236746217163371872020565 : ℝ) (7384285256604623600632 : ℝ) (7384285256604623600632 : ℝ) (27218973311617609395000000 : ℝ) (12732754383402770395000000 : ℝ) ∧
      SweepLaw.Cut a b k (-501270088715 : ℝ) (-236104308884 : ℝ) (21906242501 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ))) →
    ((2021/512000 : ℝ) ≤ f → f ≤ (4069/1024000 : ℝ) →
      (SweepLaw.Cut a b k (27564918271269445216305 : ℝ) (589307421702926292488026 : ℝ) (27564918271269445216305 : ℝ) (89118252510090067210000000 : ℝ) (43333832666395224780000000 : ℝ) ∧
      SweepLaw.Cut a b k (156253017489034427150016958192047 : ℝ) (-156253017489034427150016958192047 : ℝ) (156253017489034427150016958192047 : ℝ) (245804700390563223459235646134000000 : ℝ) (122782635308449938749205469702000000 : ℝ) ∧
      SweepLaw.Cut a b k (-475206478218314476239563 : ℝ) (14844805843324636790330 : ℝ) (14844805843324636790330 : ℝ) (54441220934258849930000000 : ℝ) (25462966684258707790000000 : ℝ) ∧
      SweepLaw.Cut a b k (-510864298397 : ℝ) (-229314385453 : ℝ) (21970548294 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ))) →
    ((4069/1024000 : ℝ) ≤ f → f ≤ (1633/409600 : ℝ) →
      (SweepLaw.Cut a b k (20377879333913390507983 : ℝ) (589051689675986805241626 : ℝ) (20377879333913390507983 : ℝ) (90046577529875870170000000 : ℝ) (43688817375287320520000000 : ℝ) ∧
      SweepLaw.Cut a b k (648210770008695980080865915985817 : ℝ) (-648210770008695980080865915985817 : ℝ) (648210770008695980080865915985817 : ℝ) (1248935668843247786391376935950000000 : ℝ) (622749650905066390980225986750000000 : ℝ) ∧
      SweepLaw.Cut a b k (-236473049647894065525501 : ℝ) (5421685418885633295979 : ℝ) (5421685418885633295979 : ℝ) (27149654911020112690000000 : ℝ) (12695055747992387310000000 : ℝ) ∧
      SweepLaw.Cut a b k (-259003583466 : ℝ) (-112020983039 : ℝ) (7931494280 : ℝ) (37437730000000 : ℝ) (17405755000000 : ℝ))) →
    ((1633/409600 : ℝ) ≤ f → f ≤ (1/250 : ℝ) →
      (SweepLaw.Cut a b k (20296703922108574051771 : ℝ) (590792357406426476403316 : ℝ) (20296703922108574051771 : ℝ) (90415027324520772350000000 : ℝ) (43841467148994874440000000 : ℝ) ∧
      SweepLaw.Cut a b k (81777391638517919653108454358049 : ℝ) (-81777391638517919653108454358049 : ℝ) (81777391638517919653108454358049 : ℝ) (156500463768102628217815598097500000 : ℝ) (78075958151090358912331494138750000 : ℝ) ∧
      SweepLaw.Cut a b k (-473660749747614974263093 : ℝ) (10872798911731968613438 : ℝ) (10872798911731968613438 : ℝ) (54285528555212888630000000 : ℝ) (25381547783891078690000000 : ℝ) ∧
      SweepLaw.Cut a b k (-522742205518 : ℝ) (-220441394330 : ℝ) (15895141507 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ))) →
    (12686423148175808693030163148/6338982676516024761630798657 : ℝ) ≤ k

private theorem check39 : claim39 := by
  unfold claim39
  intro f a b k left right r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31 r32 r33 r34 r35 r36 r37 r38
  by_cases h0 : f ≤ (347/512000 : ℝ)
  · exact check0 a b k (r0 left h0)
  have l0 := (lt_of_not_ge h0).le
  by_cases h1 : f ≤ (187/256000 : ℝ)
  · exact check1 a b k (r1 l0 h1)
  have l1 := (lt_of_not_ge h1).le
  by_cases h2 : f ≤ (107/128000 : ℝ)
  · exact check2 a b k (r2 l1 h2)
  have l2 := (lt_of_not_ge h2).le
  by_cases h3 : f ≤ (241/256000 : ℝ)
  · exact check3 a b k (r3 l2 h3)
  have l3 := (lt_of_not_ge h3).le
  by_cases h4 : f ≤ (67/64000 : ℝ)
  · exact check4 a b k (r4 l3 h4)
  have l4 := (lt_of_not_ge h4).le
  by_cases h5 : f ≤ (161/128000 : ℝ)
  · exact check5 a b k (r5 l4 h5)
  have l5 := (lt_of_not_ge h5).le
  by_cases h6 : f ≤ (47/32000 : ℝ)
  · exact check6 a b k (r6 l5 h6)
  have l6 := (lt_of_not_ge h6).le
  by_cases h7 : f ≤ (43/25600 : ℝ)
  · exact check7 a b k (r7 l6 h7)
  have l7 := (lt_of_not_ge h7).le
  by_cases h8 : f ≤ (121/64000 : ℝ)
  · exact check8 a b k (r8 l7 h8)
  have l8 := (lt_of_not_ge h8).le
  by_cases h9 : f ≤ (269/128000 : ℝ)
  · exact check9 a b k (r9 l8 h9)
  have l9 := (lt_of_not_ge h9).le
  by_cases h10 : f ≤ (37/16000 : ℝ)
  · exact check10 a b k (r10 l9 h10)
  have l10 := (lt_of_not_ge h10).le
  by_cases h11 : f ≤ (323/128000 : ℝ)
  · exact check11 a b k (r11 l10 h11)
  have l11 := (lt_of_not_ge h11).le
  by_cases h12 : f ≤ (673/256000 : ℝ)
  · exact check12 a b k (r12 l11 h12)
  have l12 := (lt_of_not_ge h12).le
  by_cases h13 : f ≤ (7/2560 : ℝ)
  · exact check13 a b k (r13 l12 h13)
  have l13 := (lt_of_not_ge h13).le
  by_cases h14 : f ≤ (727/256000 : ℝ)
  · exact check14 a b k (r14 l13 h14)
  have l14 := (lt_of_not_ge h14).le
  by_cases h15 : f ≤ (377/128000 : ℝ)
  · exact check15 a b k (r15 l14 h15)
  have l15 := (lt_of_not_ge h15).le
  by_cases h16 : f ≤ (781/256000 : ℝ)
  · exact check16 a b k (r16 l15 h16)
  have l16 := (lt_of_not_ge h16).le
  by_cases h17 : f ≤ (1589/512000 : ℝ)
  · exact check17 a b k (r17 l16 h17)
  have l17 := (lt_of_not_ge h17).le
  by_cases h18 : f ≤ (101/32000 : ℝ)
  · exact check18 a b k (r18 l17 h18)
  have l18 := (lt_of_not_ge h18).le
  by_cases h19 : f ≤ (1643/512000 : ℝ)
  · exact check19 a b k (r19 l18 h19)
  have l19 := (lt_of_not_ge h19).le
  by_cases h20 : f ≤ (167/51200 : ℝ)
  · exact check20 a b k (r20 l19 h20)
  have l20 := (lt_of_not_ge h20).le
  by_cases h21 : f ≤ (1697/512000 : ℝ)
  · exact check21 a b k (r21 l20 h21)
  have l21 := (lt_of_not_ge h21).le
  by_cases h22 : f ≤ (431/128000 : ℝ)
  · exact check22 a b k (r22 l21 h22)
  have l22 := (lt_of_not_ge h22).le
  by_cases h23 : f ≤ (1751/512000 : ℝ)
  · exact check23 a b k (r23 l22 h23)
  have l23 := (lt_of_not_ge h23).le
  by_cases h24 : f ≤ (889/256000 : ℝ)
  · exact check24 a b k (r24 l23 h24)
  have l24 := (lt_of_not_ge h24).le
  by_cases h25 : f ≤ (361/102400 : ℝ)
  · exact check25 a b k (r25 l24 h25)
  have l25 := (lt_of_not_ge h25).le
  by_cases h26 : f ≤ (229/64000 : ℝ)
  · exact check26 a b k (r26 l25 h26)
  have l26 := (lt_of_not_ge h26).le
  by_cases h27 : f ≤ (1859/512000 : ℝ)
  · exact check27 a b k (r27 l26 h27)
  have l27 := (lt_of_not_ge h27).le
  by_cases h28 : f ≤ (943/256000 : ℝ)
  · exact check28 a b k (r28 l27 h28)
  have l28 := (lt_of_not_ge h28).le
  by_cases h29 : f ≤ (1913/512000 : ℝ)
  · exact check29 a b k (r29 l28 h29)
  have l29 := (lt_of_not_ge h29).le
  by_cases h30 : f ≤ (97/25600 : ℝ)
  · exact check30 a b k (r30 l29 h30)
  have l30 := (lt_of_not_ge h30).le
  by_cases h31 : f ≤ (1967/512000 : ℝ)
  · exact check31 a b k (r31 l30 h31)
  have l31 := (lt_of_not_ge h31).le
  by_cases h32 : f ≤ (3961/1024000 : ℝ)
  · exact check32 a b k (r32 l31 h32)
  have l32 := (lt_of_not_ge h32).le
  by_cases h33 : f ≤ (997/256000 : ℝ)
  · exact check33 a b k (r33 l32 h33)
  have l33 := (lt_of_not_ge h33).le
  by_cases h34 : f ≤ (803/204800 : ℝ)
  · exact check34 a b k (r34 l33 h34)
  have l34 := (lt_of_not_ge h34).le
  by_cases h35 : f ≤ (2021/512000 : ℝ)
  · exact check35 a b k (r35 l34 h35)
  have l35 := (lt_of_not_ge h35).le
  by_cases h36 : f ≤ (4069/1024000 : ℝ)
  · exact check36 a b k (r36 l35 h36)
  have l36 := (lt_of_not_ge h36).le
  by_cases h37 : f ≤ (1633/409600 : ℝ)
  · exact check37 a b k (r37 l36 h37)
  have l37 := (lt_of_not_ge h37).le
  exact check38 a b k (r38 l37 right)

def claim40 : Prop :=
  (2 : ℝ) < (12686423148175808693030163148/6338982676516024761630798657 : ℝ)

private theorem check40 : claim40 := by
  unfold claim40
  norm_num

theorem constraints : (((((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) ∧ ((claim5 ∧ claim6) ∧ (claim7 ∧ (claim8 ∧ claim9)))) ∧ (((claim10 ∧ claim11) ∧ (claim12 ∧ (claim13 ∧ claim14))) ∧ ((claim15 ∧ claim16) ∧ (claim17 ∧ (claim18 ∧ claim19))))) ∧ ((((claim20 ∧ claim21) ∧ (claim22 ∧ (claim23 ∧ claim24))) ∧ ((claim25 ∧ claim26) ∧ (claim27 ∧ (claim28 ∧ claim29)))) ∧ (((claim30 ∧ claim31) ∧ (claim32 ∧ (claim33 ∧ claim34))) ∧ ((claim35 ∧ (claim36 ∧ claim37)) ∧ (claim38 ∧ (claim39 ∧ claim40)))))) :=
  ⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩, ⟨⟨check5, check6⟩, ⟨check7, ⟨check8, check9⟩⟩⟩⟩, ⟨⟨⟨check10, check11⟩, ⟨check12, ⟨check13, check14⟩⟩⟩, ⟨⟨check15, check16⟩, ⟨check17, ⟨check18, check19⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check20, check21⟩, ⟨check22, ⟨check23, check24⟩⟩⟩, ⟨⟨check25, check26⟩, ⟨check27, ⟨check28, check29⟩⟩⟩⟩, ⟨⟨⟨check30, check31⟩, ⟨check32, ⟨check33, check34⟩⟩⟩, ⟨⟨check35, ⟨check36, check37⟩⟩, ⟨check38, ⟨check39, check40⟩⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms SweepLaw.response
#print axioms SweepLaw.sides
#print axioms SweepLaw.combine
#print axioms SweepLaw.cancel
#print axioms SweepLaw.certified
#print axioms SweepLaw.signs
#print axioms SweepLaw.locked
