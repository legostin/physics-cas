-- Uniform lower bounds from aggregated contrasts. Clock preprocessing, prices,
-- regressions and evaluations of held measurements are external.
import PhysicsCAS.Sweep

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (19927477279529129452423284388607 : ℝ) (19927477279529129452423284388607 : ℝ) (19927477279529129452423284388607 : ℝ) (19264763907696347198487717080000000 : ℝ) (10007146943875168702610628805000000 : ℝ) ∧
      SweepLaw.Cut a b k (147048685492997687881461468057833 : ℝ) (-147048685492997687881461468057833 : ℝ) (147048685492997687881461468057833 : ℝ) (135897472153192947357835747280000000 : ℝ) (66692029799990727835208875905000000 : ℝ) ∧
      SweepLaw.Cut a b k (-46297679723724340066269 : ℝ) (20110191959408803350298 : ℝ) (20110191959408803350298 : ℝ) (24394967125631550670000000 : ℝ) (11979472938050867650000000 : ℝ) ∧
      SweepLaw.Cut a b k (-12807897891402889597236333530513 : ℝ) (-12807897891402889597236333530513 : ℝ) (12807897891402889597236333530513 : ℝ) (14020313165903907706779877440000000 : ℝ) (6910497235702465587401535654000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (1190581681542195223605338286253273 : ℝ) (1190581681542195223605338286253273 : ℝ) (1190581681542195223605338286253273 : ℝ) (843038571759227772233710417470000000 : ℝ) (419375772201323783708270824520000000 : ℝ) ∧
      SweepLaw.Cut a b k (5768953620280956008356158636203 : ℝ) (-5768953620280956008356158636203 : ℝ) (5768953620280956008356158636203 : ℝ) (5414735523750640618890738922500000 : ℝ) (2610722884147028706832007070000000 : ℝ) ∧
      SweepLaw.Cut a b k (-84594136895890096038386 : ℝ) (31911442133589004736507 : ℝ) (31911442133589004736507 : ℝ) (42496521729149058010000000 : ℝ) (20518648426721788330000000 : ℝ) ∧
      SweepLaw.Cut a b k (-115689222323489959637770726629293 : ℝ) (-115689222323489959637770726629293 : ℝ) (115689222323489959637770726629293 : ℝ) (133316195760654941336333586585000000 : ℝ) (64007361668800293680777751630000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (564574263652485296668288309279669 : ℝ) (564574263652485296668288309279669 : ℝ) (564574263652485296668288309279669 : ℝ) (194781229196288102024665815530000000 : ℝ) (98951930877088133473302270120000000 : ℝ) ∧
      SweepLaw.Cut a b k (2365559563928860426202370917604319 : ℝ) (-2365559563928860426202370917604319 : ℝ) (2365559563928860426202370917604319 : ℝ) (961227103639503527979460953610000000 : ℝ) (481560580271085396817161122300000000 : ℝ) ∧
      SweepLaw.Cut a b k (-198647126391620300725357 : ℝ) (101553379801545713395544 : ℝ) (101553379801545713395544 : ℝ) (67224228456445920790000000 : ℝ) (32609955303342307060000000 : ℝ) ∧
      SweepLaw.Cut a b k (-370055698684132771936212390883529 : ℝ) (-370055698684132771936212390883529 : ℝ) (370055698684132771936212390883529 : ℝ) (215214620766617509896010981430000000 : ℝ) (103987397129432504233578727650000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (6002617906346282821666183713458479 : ℝ) (6002617906346282821666183713458479 : ℝ) (6002617906346282821666183713458479 : ℝ) (2156689377786915586641998780170000000 : ℝ) (1058672350887123953601609814000000000 : ℝ) ∧
      SweepLaw.Cut a b k (415976573996771233894773157679341 : ℝ) (-415976573996771233894773157679341 : ℝ) (415976573996771233894773157679341 : ℝ) (164544445072325926063187480395000000 : ℝ) (81926925728500017997223117432500000 : ℝ) ∧
      SweepLaw.Cut a b k (-378537398160729769077810 : ℝ) (144875047801879944433227 : ℝ) (144875047801879944433227 : ℝ) (102142923601703198710000000 : ℝ) (48977363170201074620000000 : ℝ) ∧
      SweepLaw.Cut a b k (-289973137374877625698679871089503 : ℝ) (-289973137374877625698679871089503 : ℝ) (289973137374877625698679871089503 : ℝ) (161619322683393397427822769860000000 : ℝ) (76871609412673497484909236270000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (12237116082036158166928253731623 : ℝ) (12237116082036158166928253731623 : ℝ) (12237116082036158166928253731623 : ℝ) (4564124086138768946676787540000000 : ℝ) (2229560411886787038312846110000000 : ℝ) ∧
      SweepLaw.Cut a b k (76069783475196848114798733380159 : ℝ) (-76069783475196848114798733380159 : ℝ) (76069783475196848114798733380159 : ℝ) (36841602387784556133453159036000000 : ℝ) (17839034938609108845296683268000000 : ℝ) ∧
      SweepLaw.Cut a b k (-47367853076015284553687 : ℝ) (13329632829755373635872 : ℝ) (13329632829755373635872 : ℝ) (9717821274769238397500000 : ℝ) (4631259595085420177500000 : ℝ) ∧
      SweepLaw.Cut a b k (-3246349947875369312227055382035113 : ℝ) (-3246349947875369312227055382035113 : ℝ) (3246349947875369312227055382035113 : ℝ) (1781086744616710466233317261630000000 : ℝ) (839808052216579351336579264490000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (516047824764280366960178800238521 : ℝ) (516047824764280366960178800238521 : ℝ) (516047824764280366960178800238521 : ℝ) (106970429384351743086683393475000000 : ℝ) (56519473457896839981804769945000000 : ℝ) ∧
      SweepLaw.Cut a b k (162550138041331463661284550925367 : ℝ) (-162550138041331463661284550925367 : ℝ) (162550138041331463661284550925367 : ℝ) (35599229395878988985734844740000000 : ℝ) (19418764966987745955473302685000000 : ℝ) ∧
      SweepLaw.Cut a b k (-211258315282872647901856 : ℝ) (84763803376718160789047 : ℝ) (84763803376718160789047 : ℝ) (30243895110263898990000000 : ℝ) (14553635912370475900000000 : ℝ) ∧
      SweepLaw.Cut a b k (-527069378286228047551987799091879 : ℝ) (-527069378286228047551987799091879 : ℝ) (527069378286228047551987799091879 : ℝ) (146868191514612815450568167125000000 : ℝ) (70930281774457902259814995685000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (218184473650710199152953456352607 : ℝ) (218184473650710199152953456352607 : ℝ) (218184473650710199152953456352607 : ℝ) (86340040976113599366086778890000000 : ℝ) (43963079297133100444042993200000000 : ℝ) ∧
      SweepLaw.Cut a b k (39993558278693322969583 : ℝ) (-65893193561778762755197 : ℝ) (39993558278693322969583 : ℝ) (17267638061014945100000000 : ℝ) (8216694610759481990000000 : ℝ) ∧
      SweepLaw.Cut a b k (-51906173261193566068053 : ℝ) (10019960735600589201279 : ℝ) (10019960735600589201279 : ℝ) (6894201103623772220000000 : ℝ) (3253397547077195950000000 : ℝ) ∧
      SweepLaw.Cut a b k (-34317078247707384654619 : ℝ) (-55922295259210849262246 : ℝ) (34317078247707384654619 : ℝ) (18464651144142234530000000 : ℝ) (8599051909213650890000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (673705036258521889272719919323349 : ℝ) (673705036258521889272719919323349 : ℝ) (673705036258521889272719919323349 : ℝ) (240505864978242934874675529220000000 : ℝ) (124968120463199250080611396170000000 : ℝ) ∧
      SweepLaw.Cut a b k (10855928857437490068326 : ℝ) (-25740032182349485347753 : ℝ) (10855928857437490068326 : ℝ) (4387620136201766570000000 : ℝ) (2105200845080205185000000 : ℝ) ∧
      SweepLaw.Cut a b k (-84330228907514550594262 : ℝ) (15615421560616485504015 : ℝ) (15615421560616485504015 : ℝ) (10396956751387012440000000 : ℝ) (4900032363758502347500000 : ℝ) ∧
      SweepLaw.Cut a b k (-4371220616202282970734 : ℝ) (-8688027079160026505387 : ℝ) (4371220616202282970734 : ℝ) (2297191891145684190000000 : ℝ) (1068585124481552430000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (4619398264370294558446754403846431 : ℝ) (4619398264370294558446754403846431 : ℝ) (4619398264370294558446754403846431 : ℝ) (983352643613605319542935881850000000 : ℝ) (543942517899821974031851200790000000 : ℝ) ∧
      SweepLaw.Cut a b k (116555800554583114143447928843499 : ℝ) (-116555800554583114143447928843499 : ℝ) (116555800554583114143447928843499 : ℝ) (22424228649700056026774468675000000 : ℝ) (12365167113468036565705173337500000 : ℝ) ∧
      SweepLaw.Cut a b k (-540854526768349796716300 : ℝ) (154381700068430807420639 : ℝ) (154381700068430807420639 : ℝ) (53609522920493601250000000 : ℝ) (25287687858454475120000000 : ℝ) ∧
      SweepLaw.Cut a b k (-124653978220640836023925 : ℝ) (-135443756355732866707062 : ℝ) (124653978220640836023925 : ℝ) (33448322915656971780000000 : ℝ) (15559631559284500050000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (71680995859271308497177 : ℝ) (272070111419650955070659 : ℝ) (71680995859271308497177 : ℝ) (37627932757233576985000000 : ℝ) (19180182412669684810000000 : ℝ) ∧
      SweepLaw.Cut a b k (19108211681560448137095460540223 : ℝ) (-19108211681560448137095460540223 : ℝ) (19108211681560448137095460540223 : ℝ) (7503846465361493041367288133000000 : ℝ) (3900298418185256426849641889500000 : ℝ) ∧
      SweepLaw.Cut a b k (-263043872910488868075693 : ℝ) (46160520782299027728799 : ℝ) (46160520782299027728799 : ℝ) (28094370094602148485000000 : ℝ) (13191724145226681775000000 : ℝ) ∧
      SweepLaw.Cut a b k (-414146417265 : ℝ) (-284203079960 : ℝ) (145821942251 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (171639220877203274647769 : ℝ) (653121329587079623625310 : ℝ) (171639220877203274647769 : ℝ) (83701790351329287190000000 : ℝ) (41780310988889715160000000 : ℝ) ∧
      SweepLaw.Cut a b k (3704033899381792814162183555831793 : ℝ) (-3704033899381792814162183555831793 : ℝ) (3704033899381792814162183555831793 : ℝ) (940130194210151061135875474370000000 : ℝ) (502920281613313649123045166950000000 : ℝ) ∧
      SweepLaw.Cut a b k (-545395785336942387727352 : ℝ) (97056613556454452080669 : ℝ) (97056613556454452080669 : ℝ) (57062602363811533830000000 : ℝ) (26751506626419305920000000 : ℝ) ∧
      SweepLaw.Cut a b k (-523004609655 : ℝ) (-220239355448 : ℝ) (146536451235 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (40410280742370098511142 : ℝ) (150482317772064463939353 : ℝ) (40410280742370098511142 : ℝ) (20773099491117795335000000 : ℝ) (10221717253082506260000000 : ℝ) ∧
      SweepLaw.Cut a b k (2700794196964464061968841946303393 : ℝ) (-2700794196964464061968841946303393 : ℝ) (2700794196964464061968841946303393 : ℝ) (648197684851465550102551250505000000 : ℝ) (343508729265954896310194257695000000 : ℝ) ∧
      SweepLaw.Cut a b k (-245765809535040324311174 : ℝ) (49217318728742162909005 : ℝ) (49217318728742162909005 : ℝ) (27624939012477042290000000 : ℝ) (12920049959643630740000000 : ℝ) ∧
      SweepLaw.Cut a b k (-53976480054810034681474 : ℝ) (-12801713038859251503239 : ℝ) (12801713038859251503239 : ℝ) (6485154384241735330000000 : ℝ) (3021768461833209560000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (61240312065289151192613 : ℝ) (236044456092229285760572 : ℝ) (61240312065289151192613 : ℝ) (33612124929236219315000000 : ℝ) (16282150338387728570000000 : ℝ) ∧
      SweepLaw.Cut a b k (6501604275291143052219107428633273 : ℝ) (-6501604275291143052219107428633273 : ℝ) (6501604275291143052219107428633273 : ℝ) (1528708984743212564797015290230000000 : ℝ) (814856827271237224307637432770000000 : ℝ) ∧
      SweepLaw.Cut a b k (-7580230789826570277112 : ℝ) (1577280001185742091787 : ℝ) (1577280001185742091787 : ℝ) (838290462135133820000000 : ℝ) (390925779076889435000000 : ℝ) ∧
      SweepLaw.Cut a b k (-54315660663876034063240 : ℝ) (-11276742376637167885387 : ℝ) (11276742376637167885387 : ℝ) (5579242754789522960000000 : ℝ) (2628765604047982325000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (59207967207963273376939 : ℝ) (296813977006636624052187 : ℝ) (59207967207963273376939 : ℝ) (59492275800105297930000000 : ℝ) (28051411792868300910000000 : ℝ) ∧
      SweepLaw.Cut a b k (364395450666275534817340718902891 : ℝ) (-364395450666275534817340718902891 : ℝ) (364395450666275534817340718902891 : ℝ) (151962229151542859270461606090000000 : ℝ) (79418878033668863818357861990000000 : ℝ) ∧
      SweepLaw.Cut a b k (-734420550352 : ℝ) (119957966428 : ℝ) (80103694511 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-359991577164599771768779 : ℝ) (-37467878434023696545765 : ℝ) (37467878434023696545765 : ℝ) (34081395641488629470000000 : ℝ) (16116861103919768510000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (13282391351820599227482 : ℝ) (64290645779702924306007 : ℝ) (13282391351820599227482 : ℝ) (13182523251223313950000000 : ℝ) (6210147746917549702000000 : ℝ) ∧
      SweepLaw.Cut a b k (802549491933286966041106937169849 : ℝ) (-802549491933286966041106937169849 : ℝ) (802549491933286966041106937169849 : ℝ) (286847541037436510783842270910000000 : ℝ) (154040213621772904753431551966000000 : ℝ) ∧
      SweepLaw.Cut a b k (-747973022913 : ℝ) (202420284452 : ℝ) (80460948964 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-127487314865703089407271 : ℝ) (-12653646090456040063476 : ℝ) (12653646090456040063476 : ℝ) (11332996923876006540000000 : ℝ) (5396987739518865610000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (20285826206576017626279 : ℝ) (162895711101927320665354 : ℝ) (20285826206576017626279 : ℝ) (34884789512461311035000000 : ℝ) (16413801407230961075000000 : ℝ) ∧
      SweepLaw.Cut a b k (446291242343070553795776494243831 : ℝ) (-446291242343070553795776494243831 : ℝ) (446291242343070553795776494243831 : ℝ) (219962447341826253359534032615000000 : ℝ) (118436707046331815245294484415000000 : ℝ) ∧
      SweepLaw.Cut a b k (-751507660276 : ℝ) (266848331423 : ℝ) (46530061711 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-196894557987152254473746 : ℝ) (-10978801001227719439529 : ℝ) (10978801001227719439529 : ℝ) (16996234883349958630000000 : ℝ) (8114663211355994350000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (42319634596228847982837 : ℝ) (339150185368767115650842 : ℝ) (42319634596228847982837 : ℝ) (72276781065270770260000000 : ℝ) (33995520838146778000000000 : ℝ) ∧
      SweepLaw.Cut a b k (166590350987588737702308219472187 : ℝ) (-166590350987588737702308219472187 : ℝ) (166590350987588737702308219472187 : ℝ) (70436755226896184573513945855625000 : ℝ) (38985623235594218440676733729375000 : ℝ) ∧
      SweepLaw.Cut a b k (-750531339368 : ℝ) (310723465815 : ℝ) (46708688926 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-402733089193129257951952 : ℝ) (-22045579477376722940031 : ℝ) (22045579477376722940031 : ℝ) (33813386030796988350000000 : ℝ) (16205861719479282460000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (18903407179513284319997 : ℝ) (338187412987365467703820 : ℝ) (18903407179513284319997 : ℝ) (73431648117158509090000000 : ℝ) (34515785020993085770000000 : ℝ) ∧
      SweepLaw.Cut a b k (1782230745132748560781768549704329 : ℝ) (-1782230745132748560781768549704329 : ℝ) (1782230745132748560781768549704329 : ℝ) (1101292015513040242852559965960000000 : ℝ) (605245152063380286968920827640000000 : ℝ) ∧
      SweepLaw.Cut a b k (-748525071395 : ℝ) (338428606798 : ℝ) (21171209873 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-134844172329638978196431 : ℝ) (-3292092792701675088556 : ℝ) (3292092792701675088556 : ℝ) (11271292660605174070000000 : ℝ) (5403010897405598640000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (19098956895303358508908 : ℝ) (341689811973167112147971 : ℝ) (19098956895303358508908 : ℝ) (73974822776644167240000000 : ℝ) (34768331423459248860000000 : ℝ) ∧
      SweepLaw.Cut a b k (99424450713456600448859664233649 : ℝ) (-99424450713456600448859664233649 : ℝ) (99424450713456600448859664233649 : ℝ) (58272316942705510009761234690000000 : ℝ) (32307552886495683475727627530000000 : ℝ) ∧
      SweepLaw.Cut a b k (-747417101522 : ℝ) (349559370425 : ℝ) (21215866671 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-196311754013381924388498 : ℝ) (-6047862129445551038877 : ℝ) (6047862129445551038877 : ℝ) (16323373738563744120000000 : ℝ) (7850844347501669440000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (15113351266755431394815 : ℝ) (342839420704765413795474 : ℝ) (15113351266755431394815 : ℝ) (74324501298804139660000000 : ℝ) (34927976509018247320000000 : ℝ) ∧
      SweepLaw.Cut a b k (330763674563359827174130248159563 : ℝ) (-330763674563359827174130248159563 : ℝ) (330763674563359827174130248159563 : ℝ) (205258224854532579383774787310000000 : ℝ) (114027595695162219832074204298000000 : ℝ) ∧
      SweepLaw.Cut a b k (-746470652606 : ℝ) (357923047525 : ℝ) (16974505773 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-93461000242432087604694 : ℝ) (-2671232351035974576695 : ℝ) (2671232351035974576695 : ℝ) (7747916413507206725000000 : ℝ) (3732440259601198375000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (1871720197607615875041 : ℝ) (49061814138654677770657 : ℝ) (1871720197607615875041 : ℝ) (10642235029925083910000000 : ℝ) (5000865294003538730000000 : ℝ) ∧
      SweepLaw.Cut a b k (207363475231123120819598703892719 : ℝ) (-207363475231123120819598703892719 : ℝ) (207363475231123120819598703892719 : ℝ) (157461595813818480473067412420000000 : ℝ) (87420552351221265602265968888000000 : ℝ) ∧
      SweepLaw.Cut a b k (-745960172309 : ℝ) (362109469897 : ℝ) (14853825324 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-36441931000469821515671 : ℝ) (-1001692329173248738225 : ℝ) (1001692329173248738225 : ℝ) (3015928782600761170000000 : ℝ) (1454152870330856590000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (3284399987582549783269 : ℝ) (86078824782739505612348 : ℝ) (3284399987582549783269 : ℝ) (18655949654073019795000000 : ℝ) (8766397988640677605000000 : ℝ) ∧
      SweepLaw.Cut a b k (171990864614590907615513184948601 : ℝ) (-171990864614590907615513184948601 : ℝ) (171990864614590907615513184948601 : ℝ) (130585284519356857933361459705000000 : ℝ) (72492572633736981575827117705000000 : ℝ) ∧
      SweepLaw.Cut a b k (-745606021176 : ℝ) (364902011810 : ℝ) (14864989473 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-88672987012603803322579 : ℝ) (-2636075572944347610563 : ℝ) (2636075572944347610563 : ℝ) (7324030162871446550000000 : ℝ) (3535593603943402450000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (13173010505632657423337 : ℝ) (345196670691358294211915 : ℝ) (13173010505632657423337 : ℝ) (74750847839151404480000000 : ℝ) (35124606366651475220000000 : ℝ) ∧
      SweepLaw.Cut a b k (136422750393002537937862244497 : ℝ) (-136422750393002537937862244497 : ℝ) (136422750393002537937862244497 : ℝ) (103576763250563622322105220000000 : ℝ) (57493118596248606892088200000000 : ℝ) ∧
      SweepLaw.Cut a b k (-745240789112 : ℝ) (367695775580 : ℝ) (14876153723 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-40926001025032895303760 : ℝ) (-673048401932413709781 : ℝ) (673048401932413709781 : ℝ) (3346624653905512400000000 : ℝ) (1617543753234097990000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (1886895990112472162820 : ℝ) (49439540340166826361367 : ℝ) (1886895990112472162820 : ℝ) (10696684258959004370000000 : ℝ) (5026156979866288010000000 : ℝ) ∧
      SweepLaw.Cut a b k (255488402927404058314760354539429 : ℝ) (-255488402927404058314760354539429 : ℝ) (255488402927404058314760354539429 : ℝ) (193988331800910139942199941675000000 : ℝ) (107665600294196968477966097175000000 : ℝ) ∧
      SweepLaw.Cut a b k (-744864462347 : ℝ) (370490715484 : ℝ) (14887317872 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-13073922439315348696251 : ℝ) (-214395275228532369782 : ℝ) (214395275228532369782 : ℝ) (1066652388344259890000000 : ℝ) (516056603111902270000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (13243383398911734225065 : ℝ) (346955603216788705907836 : ℝ) (13243383398911734225065 : ℝ) (75001621529222768230000000 : ℝ) (35241068023899086470000000 : ℝ) ∧
      SweepLaw.Cut a b k (583349924224138314732929554271 : ℝ) (-583349924224138314732929554271 : ℝ) (583349924224138314732929554271 : ℝ) (425747132809977393037274850000000 : ℝ) (236261462648118478703926370000000 : ℝ) ∧
      SweepLaw.Cut a b k (-744477027577 : ℝ) (373286785898 : ℝ) (14898482122 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-251245540665640393138252 : ℝ) (-4108803196801786268719 : ℝ) (4108803196801786268719 : ℝ) (20453184770092462080000000 : ℝ) (9904966053655672620000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (2213057308432245941809 : ℝ) (57972183687615509489874 : ℝ) (2213057308432245941809 : ℝ) (12520889996251702950000000 : ℝ) (5883085408582749210000000 : ℝ) ∧
      SweepLaw.Cut a b k (232595665305818213766210057559 : ℝ) (-232595665305818213766210057559 : ℝ) (232595665305818213766210057559 : ℝ) (175939930781940771706033686000000 : ℝ) (97620337493274567796460596000000 : ℝ) ∧
      SweepLaw.Cut a b k (-744078471514 : ℝ) (376083940982 : ℝ) (14909646333 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-127039466967763391274772 : ℝ) (-2072084427567514034605 : ℝ) (2072084427567514034605 : ℝ) (10320056643279789595000000 : ℝ) (5002466387088287735000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (13313152285938225115405 : ℝ) (348709247969272807441156 : ℝ) (13313152285938225115405 : ℝ) (75247942174497892270000000 : ℝ) (35355430745421075010000000 : ℝ) ∧
      SweepLaw.Cut a b k (115883604430038277238383217570981 : ℝ) (-115883604430038277238383217570981 : ℝ) (115883604430038277238383217570981 : ℝ) (88120192366107910622768804858750000 : ℝ) (48886315889659337825671509888750000 : ℝ) ∧
      SweepLaw.Cut a b k (-743668780941 : ℝ) (378882134800 : ℝ) (14920810521 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-256904591057201675749821 : ℝ) (-4179606796054869034273 : ℝ) (4179606796054869034273 : ℝ) (20827178098000051550000000 : ℝ) (10104974082937975630000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (3336951957645015072957 : ℝ) (87396002491526827815408 : ℝ) (3336951957645015072957 : ℝ) (18842356291604484370000000 : ℝ) (8852955380809642390000000 : ℝ) ∧
      SweepLaw.Cut a b k (187338095679092732381584525872183 : ℝ) (-187338095679092732381584525872183 : ℝ) (187338095679092732381584525872183 : ℝ) (137140907492554421941263937910000000 : ℝ) (76069562085420513305281781270000000 : ℝ) ∧
      SweepLaw.Cut a b k (-743247943215 : ℝ) (381681321393 : ℝ) (14931974732 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-259722397467008628171879 : ℝ) (-4215116597054826317111 : ℝ) (4215116597054826317111 : ℝ) (21014376387869737410000000 : ℝ) (10205088448392808770000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (3345577353578408356383 : ℝ) (87614339237427365573205 : ℝ) (3345577353578408356383 : ℝ) (18872446501779482855000000 : ℝ) (8866920851471498135000000 : ℝ) ∧
      SweepLaw.Cut a b k (116647368623949408925748561530481 : ℝ) (-116647368623949408925748561530481 : ℝ) (116647368623949408925748561530481 : ℝ) (85509255253179792447383143090000000 : ℝ) (47422245096725798393119091570000000 : ℝ) ∧
      SweepLaw.Cut a b k (-742815945431 : ℝ) (384481454646 : ℝ) (14943138881 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-21877686543597613051469 : ℝ) (-354224818078966761101 : ℝ) (354224818078966761101 : ℝ) (1766808776409828760000000 : ℝ) (858772860607289330000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (6708328104876633904189 : ℝ) (175664629171407951256541 : ℝ) (6708328104876633904189 : ℝ) (37804510897769060390000000 : ℝ) (17761507517840863010000000 : ℝ) ∧
      SweepLaw.Cut a b k (464826264572005288272384310778069 : ℝ) (-464826264572005288272384310778069 : ℝ) (464826264572005288272384310778069 : ℝ) (341250023631622308636499587395000000 : ℝ) (189217799913852976215505863975000000 : ℝ) ∧
      SweepLaw.Cut a b k (-742372775180 : ℝ) (387282488442 : ℝ) (14954303131 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-132667000050215141334767 : ℝ) (-2143175040012188689108 : ℝ) (2143175040012188689108 : ℝ) (10694581028443944340000000 : ℝ) (5202765091068224240000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (1298179600109563499929 : ℝ) (29442194897112613531175 : ℝ) (1298179600109563499929 : ℝ) (6317409124822208190000000 : ℝ) (2968100820920130330000000 : ℝ) ∧
      SweepLaw.Cut a b k (475115303710494078695406132274733 : ℝ) (-475115303710494078695406132274733 : ℝ) (475115303710494078695406132274733 : ℝ) (345633333464642724809624046895000000 : ℝ) (191989811287330163745351766805000000 : ℝ) ∧
      SweepLaw.Cut a b k (-741687044592 : ℝ) (391485626385 : ℝ) (17108476190 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-16905419390357905624383 : ℝ) (-310596507917466122440 : ℝ) (310596507917466122440 : ℝ) (1357156764836036885000000 : ℝ) (661558439285200690000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (340283463362754950474 : ℝ) (7718059559268997654571 : ℝ) (340283463362754950474 : ℝ) (1653056422405271425000000 : ℝ) (776623370866246045000000 : ℝ) ∧
      SweepLaw.Cut a b k (471478711403723178315733911430309 : ℝ) (-471478711403723178315733911430309 : ℝ) (471478711403723178315733911430309 : ℝ) (344176380134683802006189299370000000 : ℝ) (191100613053728794982802595590000000 : ℝ) ∧
      SweepLaw.Cut a b k (-740733520547 : ℝ) (397092529889 : ℝ) (17130804589 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-92011721904166195961989 : ℝ) (-1683026861593254152008 : ℝ) (1683026861593254152008 : ℝ) (7363384547198531990000000 : ℝ) (3595282533352792750000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (3931790784531525429077 : ℝ) (89187186814443645277040 : ℝ) (3931790784531525429077 : ℝ) (19066932434917586290000000 : ℝ) (8957498799531217150000000 : ℝ) ∧
      SweepLaw.Cut a b k (58477017875008586744203661353659 : ℝ) (-58477017875008586744203661353659 : ℝ) (58477017875008586744203661353659 : ℝ) (42855510346556982569311407767500000 : ℝ) (23784004163961271664429276492500000 : ℝ) ∧
      SweepLaw.Cut a b k (-739735091811 : ℝ) (402702200373 : ℝ) (17153132988 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-40221323858404548382635 : ℝ) (-732700255015911915246 : ℝ) (732700255015911915246 : ℝ) (3209465553319535500000000 : ℝ) (1569573160671155840000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (5266839478301987203218 : ℝ) (119486706157962635539111 : ℝ) (5266839478301987203218 : ℝ) (25496763386618136490000000 : ℝ) (11977719949688112970000000 : ℝ) ∧
      SweepLaw.Cut a b k (941035218905157979381501782690029 : ℝ) (-941035218905157979381501782690029 : ℝ) (941035218905157979381501782690029 : ℝ) (666277683998636103084438609460000000 : ℝ) (369578422593892914564497489720000000 : ℝ) ∧
      SweepLaw.Cut a b k (-738691667969 : ℝ) (408314264677 : ℝ) (17175461387 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-71757028057059429611470 : ℝ) (-1302250938798634838817 : ℝ) (1302250938798634838817 : ℝ) (5710700234647525290000000 : ℝ) (2797104025819351110000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (15873097011570807085483 : ℝ) (360164611364740200617149 : ℝ) (15873097011570807085483 : ℝ) (76708254774949686740000000 : ℝ) (36034158760539082760000000 : ℝ) ∧
      SweepLaw.Cut a b k (466762171751139568277102330443657 : ℝ) (-466762171751139568277102330443657 : ℝ) (466762171751139568277102330443657 : ℝ) (332126561396014096867267964440000000 : ℝ) (184119586075818085332048974000000000 : ℝ) ∧
      SweepLaw.Cut a b k (-368801580961 : ℝ) (206964174112 : ℝ) (8598894893 : ℝ) (37437730000000 : ℝ) (17405755000000 : ℝ) ∧
      SweepLaw.Cut a b k (-292470803964633753060084 : ℝ) (-5289382463119143568523 : ℝ) (5289382463119143568523 : ℝ) (23219756763235491950000000 : ℝ) (11390046990954973930000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (5314963576259162790691 : ℝ) (120620661920261732658123 : ℝ) (5314963576259162790691 : ℝ) (25640534015277743470000000 : ℝ) (12044327285976914530000000 : ℝ) ∧
      SweepLaw.Cut a b k (925969930626479283684409607482219 : ℝ) (-925969930626479283684409607482219 : ℝ) (925969930626479283684409607482219 : ℝ) (662501632354402491518882072320000000 : ℝ) (367032330799460232208749950420000000 : ℝ) ∧
      SweepLaw.Cut a b k (-736469489524 : ℝ) (419544075445 : ℝ) (17220118185 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-49646074870327350645449 : ℝ) (-895005642885320179302 : ℝ) (895005642885320179302 : ℝ) (3932850528732325460000000 : ℝ) (1931982031655116240000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (8007945774321606846853 : ℝ) (181776001340687408889065 : ℝ) (8007945774321606846853 : ℝ) (38565155394864108515000000 : ℝ) (18114809617453107485000000 : ℝ) ∧
      SweepLaw.Cut a b k (46411045380838731176528666662439 : ℝ) (-46411045380838731176528666662439 : ℝ) (46411045380838731176528666662439 : ℝ) (35555192956702173114926454088750000 : ℝ) (19682842113029298181567556976250000 : ℝ) ∧
      SweepLaw.Cut a b k (-735290570138 : ℝ) (425161069285 : ℝ) (17242446646 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-18952759994750936003935 : ℝ) (-340684614773858925039 : ℝ) (340684614773858925039 : ℝ) (1498426057463763718750000 : ℝ) (737121191333673976250000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (2681015214054277084303 : ℝ) (60872404107759651570582 : ℝ) (2681015214054277084303 : ℝ) (12889060027931201820000000 : ℝ) (6054010191162248160000000 : ℝ) ∧
      SweepLaw.Cut a b k (1802679505564627238592768171483 : ℝ) (-1802679505564627238592768171483 : ℝ) (1802679505564627238592768171483 : ℝ) (1410491755816056642407216584500000 : ℝ) (779880557642669240900580003250000 : ℝ) ∧
      SweepLaw.Cut a b k (-734066326094 : ℝ) (430778951713 : ℝ) (17264775006 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-308573052541337505277669 : ℝ) (-5532138226144870595731 : ℝ) (5532138226144870595731 : ℝ) (24352874650152072750000000 : ℝ) (11996174908930804890000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (20523682683982338541101 : ℝ) (368907694011919115906254 : ℝ) (20523682683982338541101 : ℝ) (77677952999906419910000000 : ℝ) (36485975796010380770000000 : ℝ) ∧
      SweepLaw.Cut a b k (4818494882414490788761981659031 : ℝ) (-4818494882414490788761981659031 : ℝ) (4818494882414490788761981659031 : ℝ) (3422902969945476631702062033125000 : ℝ) (1897391448239329336709999216875000 : ℝ) ∧
      SweepLaw.Cut a b k (-732144814639 : ℝ) (439206611646 : ℝ) (21573121101 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-318334909585305079021698 : ℝ) (-7046841526002588172157 : ℝ) (7046841526002588172157 : ℝ) (25008410306464577670000000 : ℝ) (12357641656229066790000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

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
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (10341582552761684954025 : ℝ) (186090330720781780062534 : ℝ) (10341582552761684954025 : ℝ) (39028924142141296835000000 : ℝ) (18330785617552926485000000 : ℝ) ∧
      SweepLaw.Cut a b k (180810249999203463597388960176669 : ℝ) (-180810249999203463597388960176669 : ℝ) (180810249999203463597388960176669 : ℝ) (135168804424334641214720371852500000 : ℝ) (74672195602780316911344013310000000 : ℝ) ∧
      SweepLaw.Cut a b k (-729423497211 : ℝ) (450443052728 : ℝ) (21617777961 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-82182165137322285364166 : ℝ) (-1810558194200941389045 : ℝ) (1810558194200941389045 : ℝ) (6441575508588132777500000 : ℝ) (3190772707778290532500000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

private theorem check39 : claim39 := by
  unfold claim39
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim40 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (1389217773765130308192 : ℝ) (25027909104061973312157 : ℝ) (1389217773765130308192 : ℝ) (5227916664970901738000000 : ℝ) (2455214557335015194000000 : ℝ) ∧
      SweepLaw.Cut a b k (122107013293947401537928824465391 : ℝ) (-122107013293947401537928824465391 : ℝ) (122107013293947401537928824465391 : ℝ) (373248577690957691214693122060000000 : ℝ) (205060979937121272546357581450000000 : ℝ) ∧
      SweepLaw.Cut a b k (-726519650238 : ℝ) (461676186686 : ℝ) (21662434759 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-169475802063449825542941 : ℝ) (-3719319588676205338937 : ℝ) (3719319588676205338937 : ℝ) (13262572718149239710000000 : ℝ) (6584532626335823110000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

private theorem check40 : claim40 := by
  unfold claim40
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim41 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (47807674994843074656361 : ℝ) (389142427207005298884498 : ℝ) (47807674994843074656361 : ℝ) (79514744086226945920000000 : ℝ) (37351573119261452020000000 : ℝ) ∧
      SweepLaw.Cut a b k (28627249058578231199487116039761 : ℝ) (-28627249058578231199487116039761 : ℝ) (28627249058578231199487116039761 : ℝ) (35083870235788263988946749790000000 : ℝ) (19478263290474110391356024736875000 : ℝ) ∧
      SweepLaw.Cut a b k (-143691712103 : ℝ) (97944865552 : ℝ) (9484639582 : ℝ) (14975092000000 : ℝ) (6962302000000 : ℝ) ∧
      SweepLaw.Cut a b k (-374230186642375009949928 : ℝ) (-17139936994762617390817 : ℝ) (17139936994762617390817 : ℝ) (28952296241516149360000000 : ℝ) (14532336887774870300000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

private theorem check41 : claim41 := by
  unfold claim41
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim42 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (17086230874726265369083 : ℝ) (82183831398707372462731 : ℝ) (17086230874726265369083 : ℝ) (16269668936618080920000000 : ℝ) (7643164690128409140000000 : ℝ) ∧
      SweepLaw.Cut a b k (434972761818123830246426341210377 : ℝ) (-434972761818123830246426341210377 : ℝ) (434972761818123830246426341210377 : ℝ) (306678150598926048757355987265000000 : ℝ) (167856091219703938099367664550000000 : ℝ) ∧
      SweepLaw.Cut a b k (-694416176524 : ℝ) (556585871103 : ℝ) (81889966831 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-220449643779999689961247 : ℝ) (-16637409775105993774988 : ℝ) (16637409775105993774988 : ℝ) (17108249501986977095000000 : ℝ) (8717634689263799635000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

private theorem check42 : claim42 := by
  unfold claim42
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim43 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (40323972379879229155750 : ℝ) (108610121306827425402127 : ℝ) (40323972379879229155750 : ℝ) (20706216998777955720000000 : ℝ) (9728247751942729035000000 : ℝ) ∧
      SweepLaw.Cut a b k (1091543480476978690580093562747581 : ℝ) (-1091543480476978690580093562747581 : ℝ) (1091543480476978690580093562747581 : ℝ) (438300656394106526561326999325000000 : ℝ) (231727835634675037684387079160000000 : ℝ) ∧
      SweepLaw.Cut a b k (-626440297549 : ℝ) (686047821271 : ℝ) (150823504751 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-14548496870647949511358 : ℝ) (-4727765465491828162475 : ℝ) (4727765465491828162475 : ℝ) (3021533208160160460000000 : ℝ) (1550941579507707640000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

private theorem check43 : claim43 := by
  unfold claim43
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim44 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (35957817402646940870769 : ℝ) (49262056051386537301031 : ℝ) (35957817402646940870769 : ℝ) (9609547912012700010000000 : ℝ) (4515032206637012220000000 : ℝ) ∧
      SweepLaw.Cut a b k (5000594711044113778122166225593871 : ℝ) (-5000594711044113778122166225593871 : ℝ) (5000594711044113778122166225593871 : ℝ) (1112557356629011272357681176770000000 : ℝ) (574853406585300824965615566900000000 : ℝ) ∧
      SweepLaw.Cut a b k (-414713995037 : ℝ) (908755826679 : ℝ) (288690580676 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-865479314095635476049161748293659 : ℝ) (-865479314095635476049161748293659 : ℝ) (865479314095635476049161748293659 : ℝ) (292069107931153071182626392142500000 : ℝ) (150561311827112427089951610067500000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

private theorem check44 : claim44 := by
  unfold claim44
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim45 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (16040017165649167105048 : ℝ) (27029938238855485293951 : ℝ) (16040017165649167105048 : ℝ) (4144852415680887810000000 : ℝ) (1939247431409049330000000 : ℝ) ∧
      SweepLaw.Cut a b k (22746095782126640952343 : ℝ) (-13593005434790541921463 : ℝ) (13593005434790541921463 : ℝ) (2867013404272886320000000 : ℝ) (1422611592572179780000000 : ℝ) ∧
      SweepLaw.Cut a b k (-72951720751329603337852 : ℝ) (138319781500479121327845 : ℝ) (72951720751329603337852 : ℝ) (19094393614957920030000000 : ℝ) (9426090569747826810000000 : ℝ) ∧
      SweepLaw.Cut a b k (-449728851513369794940790891088851 : ℝ) (-449728851513369794940790891088851 : ℝ) (449728851513369794940790891088851 : ℝ) (148943586297222175909722178297500000 : ℝ) (77873638270656946310598232205000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

private theorem check45 : claim45 := by
  unfold claim45
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim46 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (454028415481 : ℝ) (1023233286322 : ℝ) (291548616387 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (304368918591852774576006 : ℝ) (-123483104268014395807327 : ℝ) (123483104268014395807327 : ℝ) (35014352343808938665000000 : ℝ) (16554014882711991775000000 : ℝ) ∧
      SweepLaw.Cut a b k (-9548190413865309514736343011353 : ℝ) (9548190413865309514736343011353 : ℝ) (9548190413865309514736343011353 : ℝ) (2872432889745600295600715561718750 : ℝ) (1514145888643229400127760379843750 : ℝ) ∧
      SweepLaw.Cut a b k (-705181805213991255568811409925717 : ℝ) (-705181805213991255568811409925717 : ℝ) (705181805213991255568811409925717 : ℝ) (227382169538949159189350828120000000 : ℝ) (122368876644188763692261655385000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

private theorem check46 : claim46 := by
  unfold claim46
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim47 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (856466246618 : ℝ) (750811128749 : ℝ) (292977634192 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (279296333380820631989578 : ℝ) (-139035332914658060553343 : ℝ) (139035332914658060553343 : ℝ) (37189101306486699215000000 : ℝ) (17501844113516843675000000 : ℝ) ∧
      SweepLaw.Cut a b k (-1810134625011388440227439375429047 : ℝ) (1810134625011388440227439375429047 : ℝ) (1810134625011388440227439375429047 : ℝ) (680590822220489356101255313140000000 : ℝ) (370902703066355062546517304400000000 : ℝ) ∧
      SweepLaw.Cut a b k (-6451599404245125874834 : ℝ) (-9615770629768136867979 : ℝ) (6451599404245125874834 : ℝ) (1955060387631422927500000 : ℝ) (1035381683874373130000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

private theorem check47 : claim47 := by
  unfold claim47
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim48 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (1087815724509 : ℝ) (308547740856 : ℝ) (294406652098 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (27912410702318336752938 : ℝ) (-11833269621593915263831 : ℝ) (11833269621593915263831 : ℝ) (3016837312518311622500000 : ℝ) (1411833346509488540000000 : ℝ) ∧
      SweepLaw.Cut a b k (-685277506887873719369991103498719 : ℝ) (685277506887873719369991103498719 : ℝ) (685277506887873719369991103498719 : ℝ) (298052623287746992498984507380000000 : ℝ) (165450599439693852023692455160000000 : ℝ) ∧
      SweepLaw.Cut a b k (-7455443895936924785721 : ℝ) (-22958578079059954273913 : ℝ) (7455443895936924785721 : ℝ) (2260429987741797812000000 : ℝ) (1203428491703958736000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

private theorem check48 : claim48 := by
  unfold claim48
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim49 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (40438008124286429744411 : ℝ) (5026975302521255207399 : ℝ) (5026975302521255207399 : ℝ) (2818455005202417194000000 : ℝ) (1324278514607998521000000 : ℝ) ∧
      SweepLaw.Cut a b k (25569415306426262482963 : ℝ) (-4015171569477193420637 : ℝ) (4015171569477193420637 : ℝ) (1897360971266260810000000 : ℝ) (883199700310470535000000 : ℝ) ∧
      SweepLaw.Cut a b k (-130426568792751103581978591099533 : ℝ) (130426568792751103581978591099533 : ℝ) (130426568792751103581978591099533 : ℝ) (97221814673221084816212373866000000 : ℝ) (53094319807729272748107171060000000 : ℝ) ∧
      SweepLaw.Cut a b k (-825506371043845652798 : ℝ) (-3889633645806043147253 : ℝ) (825506371043845652798 : ℝ) (473842249764517990000000 : ℝ) (239429688621171100000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

private theorem check49 : claim49 := by
  unfold claim49
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim50 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (69108980111266052963389 : ℝ) (8261616143884371413919 : ℝ) (8261616143884371413919 : ℝ) (5033488421889323190000000 : ℝ) (2376199888617556625000000 : ℝ) ∧
      SweepLaw.Cut a b k (518659841991 : ℝ) (-158606044235 : ℝ) (79698805973 : ℝ) (37437730000000 : ℝ) (17405755000000 : ℝ) ∧
      SweepLaw.Cut a b k (-236690760682672760539296236635707 : ℝ) (236690760682672760539296236635707 : ℝ) (236690760682672760539296236635707 : ℝ) (78287475211367596160482090600000000 : ℝ) (42725798421568007550996081053000000 : ℝ) ∧
      SweepLaw.Cut a b k (-26515120272675027554706 : ℝ) (-127942647705918648852851 : ℝ) (26515120272675027554706 : ℝ) (13357795257225505650000000 : ℝ) (6466446915783917120000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

private theorem check50 : claim50 := by
  unfold claim50
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim51 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (132494280454051547874270 : ℝ) (16112698421167357150447 : ℝ) (16112698421167357150447 : ℝ) (10227730129404690422000000 : ℝ) (4839462981824198500000000 : ℝ) ∧
      SweepLaw.Cut a b k (910025293516 : ℝ) (-537624136895 : ℝ) (160112120868 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-7304094390216480119635675203321 : ℝ) (7304094390216480119635675203321 : ℝ) (7304094390216480119635675203321 : ℝ) (2551947613720057546714129652000000 : ℝ) (1373422042963299949410676105920000 : ℝ) ∧
      SweepLaw.Cut a b k (-133230164927114359399013 : ℝ) (-779318928668109651969461 : ℝ) (133230164927114359399013 : ℝ) (67630486691752084600000000 : ℝ) (31922094495924948220000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

private theorem check51 : claim51 := by
  unfold claim51
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim52 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (1052923356173314577951231 : ℝ) (140555085105226765924134 : ℝ) (140555085105226765924134 : ℝ) (87533444477131060670000000 : ℝ) (41576639730760201680000000 : ℝ) ∧
      SweepLaw.Cut a b k (731753165342 : ℝ) (-717778820319 : ℝ) (160826629751 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-760519359341845289702303800560061 : ℝ) (760519359341845289702303800560061 : ℝ) (760519359341845289702303800560061 : ℝ) (392155445644849003021162161280000000 : ℝ) (209839520001128139241278237130000000 : ℝ) ∧
      SweepLaw.Cut a b k (-30610332797378392081411 : ℝ) (-171271964890157655169677 : ℝ) (30610332797378392081411 : ℝ) (15018781239594771070000000 : ℝ) (7066053681498673240000000 : ℝ)) →
      (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

private theorem check52 : claim52 := by
  unfold claim52
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim53 : Prop :=
  ∀ f a b k : ℝ, (1/1600 : ℝ) ≤ f → f ≤ (1/100 : ℝ) →
    ((1/1600 : ℝ) ≤ f → f ≤ (79/102400 : ℝ) →
      (SweepLaw.Cut a b k (19927477279529129452423284388607 : ℝ) (19927477279529129452423284388607 : ℝ) (19927477279529129452423284388607 : ℝ) (19264763907696347198487717080000000 : ℝ) (10007146943875168702610628805000000 : ℝ) ∧
      SweepLaw.Cut a b k (147048685492997687881461468057833 : ℝ) (-147048685492997687881461468057833 : ℝ) (147048685492997687881461468057833 : ℝ) (135897472153192947357835747280000000 : ℝ) (66692029799990727835208875905000000 : ℝ) ∧
      SweepLaw.Cut a b k (-46297679723724340066269 : ℝ) (20110191959408803350298 : ℝ) (20110191959408803350298 : ℝ) (24394967125631550670000000 : ℝ) (11979472938050867650000000 : ℝ) ∧
      SweepLaw.Cut a b k (-12807897891402889597236333530513 : ℝ) (-12807897891402889597236333530513 : ℝ) (12807897891402889597236333530513 : ℝ) (14020313165903907706779877440000000 : ℝ) (6910497235702465587401535654000000 : ℝ))) →
    ((79/102400 : ℝ) ≤ f → f ≤ (47/51200 : ℝ) →
      (SweepLaw.Cut a b k (1190581681542195223605338286253273 : ℝ) (1190581681542195223605338286253273 : ℝ) (1190581681542195223605338286253273 : ℝ) (843038571759227772233710417470000000 : ℝ) (419375772201323783708270824520000000 : ℝ) ∧
      SweepLaw.Cut a b k (5768953620280956008356158636203 : ℝ) (-5768953620280956008356158636203 : ℝ) (5768953620280956008356158636203 : ℝ) (5414735523750640618890738922500000 : ℝ) (2610722884147028706832007070000000 : ℝ) ∧
      SweepLaw.Cut a b k (-84594136895890096038386 : ℝ) (31911442133589004736507 : ℝ) (31911442133589004736507 : ℝ) (42496521729149058010000000 : ℝ) (20518648426721788330000000 : ℝ) ∧
      SweepLaw.Cut a b k (-115689222323489959637770726629293 : ℝ) (-115689222323489959637770726629293 : ℝ) (115689222323489959637770726629293 : ℝ) (133316195760654941336333586585000000 : ℝ) (64007361668800293680777751630000000 : ℝ))) →
    ((47/51200 : ℝ) ≤ f → f ≤ (31/25600 : ℝ) →
      (SweepLaw.Cut a b k (564574263652485296668288309279669 : ℝ) (564574263652485296668288309279669 : ℝ) (564574263652485296668288309279669 : ℝ) (194781229196288102024665815530000000 : ℝ) (98951930877088133473302270120000000 : ℝ) ∧
      SweepLaw.Cut a b k (2365559563928860426202370917604319 : ℝ) (-2365559563928860426202370917604319 : ℝ) (2365559563928860426202370917604319 : ℝ) (961227103639503527979460953610000000 : ℝ) (481560580271085396817161122300000000 : ℝ) ∧
      SweepLaw.Cut a b k (-198647126391620300725357 : ℝ) (101553379801545713395544 : ℝ) (101553379801545713395544 : ℝ) (67224228456445920790000000 : ℝ) (32609955303342307060000000 : ℝ) ∧
      SweepLaw.Cut a b k (-370055698684132771936212390883529 : ℝ) (-370055698684132771936212390883529 : ℝ) (370055698684132771936212390883529 : ℝ) (215214620766617509896010981430000000 : ℝ) (103987397129432504233578727650000000 : ℝ))) →
    ((31/25600 : ℝ) ≤ f → f ≤ (77/51200 : ℝ) →
      (SweepLaw.Cut a b k (6002617906346282821666183713458479 : ℝ) (6002617906346282821666183713458479 : ℝ) (6002617906346282821666183713458479 : ℝ) (2156689377786915586641998780170000000 : ℝ) (1058672350887123953601609814000000000 : ℝ) ∧
      SweepLaw.Cut a b k (415976573996771233894773157679341 : ℝ) (-415976573996771233894773157679341 : ℝ) (415976573996771233894773157679341 : ℝ) (164544445072325926063187480395000000 : ℝ) (81926925728500017997223117432500000 : ℝ) ∧
      SweepLaw.Cut a b k (-378537398160729769077810 : ℝ) (144875047801879944433227 : ℝ) (144875047801879944433227 : ℝ) (102142923601703198710000000 : ℝ) (48977363170201074620000000 : ℝ) ∧
      SweepLaw.Cut a b k (-289973137374877625698679871089503 : ℝ) (-289973137374877625698679871089503 : ℝ) (289973137374877625698679871089503 : ℝ) (161619322683393397427822769860000000 : ℝ) (76871609412673497484909236270000000 : ℝ))) →
    ((77/51200 : ℝ) ≤ f → f ≤ (23/12800 : ℝ) →
      (SweepLaw.Cut a b k (12237116082036158166928253731623 : ℝ) (12237116082036158166928253731623 : ℝ) (12237116082036158166928253731623 : ℝ) (4564124086138768946676787540000000 : ℝ) (2229560411886787038312846110000000 : ℝ) ∧
      SweepLaw.Cut a b k (76069783475196848114798733380159 : ℝ) (-76069783475196848114798733380159 : ℝ) (76069783475196848114798733380159 : ℝ) (36841602387784556133453159036000000 : ℝ) (17839034938609108845296683268000000 : ℝ) ∧
      SweepLaw.Cut a b k (-47367853076015284553687 : ℝ) (13329632829755373635872 : ℝ) (13329632829755373635872 : ℝ) (9717821274769238397500000 : ℝ) (4631259595085420177500000 : ℝ) ∧
      SweepLaw.Cut a b k (-3246349947875369312227055382035113 : ℝ) (-3246349947875369312227055382035113 : ℝ) (3246349947875369312227055382035113 : ℝ) (1781086744616710466233317261630000000 : ℝ) (839808052216579351336579264490000000 : ℝ))) →
    ((23/12800 : ℝ) ≤ f → f ≤ (61/25600 : ℝ) →
      (SweepLaw.Cut a b k (516047824764280366960178800238521 : ℝ) (516047824764280366960178800238521 : ℝ) (516047824764280366960178800238521 : ℝ) (106970429384351743086683393475000000 : ℝ) (56519473457896839981804769945000000 : ℝ) ∧
      SweepLaw.Cut a b k (162550138041331463661284550925367 : ℝ) (-162550138041331463661284550925367 : ℝ) (162550138041331463661284550925367 : ℝ) (35599229395878988985734844740000000 : ℝ) (19418764966987745955473302685000000 : ℝ) ∧
      SweepLaw.Cut a b k (-211258315282872647901856 : ℝ) (84763803376718160789047 : ℝ) (84763803376718160789047 : ℝ) (30243895110263898990000000 : ℝ) (14553635912370475900000000 : ℝ) ∧
      SweepLaw.Cut a b k (-527069378286228047551987799091879 : ℝ) (-527069378286228047551987799091879 : ℝ) (527069378286228047551987799091879 : ℝ) (146868191514612815450568167125000000 : ℝ) (70930281774457902259814995685000000 : ℝ))) →
    ((61/25600 : ℝ) ≤ f → f ≤ (137/51200 : ℝ) →
      (SweepLaw.Cut a b k (218184473650710199152953456352607 : ℝ) (218184473650710199152953456352607 : ℝ) (218184473650710199152953456352607 : ℝ) (86340040976113599366086778890000000 : ℝ) (43963079297133100444042993200000000 : ℝ) ∧
      SweepLaw.Cut a b k (39993558278693322969583 : ℝ) (-65893193561778762755197 : ℝ) (39993558278693322969583 : ℝ) (17267638061014945100000000 : ℝ) (8216694610759481990000000 : ℝ) ∧
      SweepLaw.Cut a b k (-51906173261193566068053 : ℝ) (10019960735600589201279 : ℝ) (10019960735600589201279 : ℝ) (6894201103623772220000000 : ℝ) (3253397547077195950000000 : ℝ) ∧
      SweepLaw.Cut a b k (-34317078247707384654619 : ℝ) (-55922295259210849262246 : ℝ) (34317078247707384654619 : ℝ) (18464651144142234530000000 : ℝ) (8599051909213650890000000 : ℝ))) →
    ((137/51200 : ℝ) ≤ f → f ≤ (19/6400 : ℝ) →
      (SweepLaw.Cut a b k (673705036258521889272719919323349 : ℝ) (673705036258521889272719919323349 : ℝ) (673705036258521889272719919323349 : ℝ) (240505864978242934874675529220000000 : ℝ) (124968120463199250080611396170000000 : ℝ) ∧
      SweepLaw.Cut a b k (10855928857437490068326 : ℝ) (-25740032182349485347753 : ℝ) (10855928857437490068326 : ℝ) (4387620136201766570000000 : ℝ) (2105200845080205185000000 : ℝ) ∧
      SweepLaw.Cut a b k (-84330228907514550594262 : ℝ) (15615421560616485504015 : ℝ) (15615421560616485504015 : ℝ) (10396956751387012440000000 : ℝ) (4900032363758502347500000 : ℝ) ∧
      SweepLaw.Cut a b k (-4371220616202282970734 : ℝ) (-8688027079160026505387 : ℝ) (4371220616202282970734 : ℝ) (2297191891145684190000000 : ℝ) (1068585124481552430000000 : ℝ))) →
    ((19/6400 : ℝ) ≤ f → f ≤ (91/25600 : ℝ) →
      (SweepLaw.Cut a b k (4619398264370294558446754403846431 : ℝ) (4619398264370294558446754403846431 : ℝ) (4619398264370294558446754403846431 : ℝ) (983352643613605319542935881850000000 : ℝ) (543942517899821974031851200790000000 : ℝ) ∧
      SweepLaw.Cut a b k (116555800554583114143447928843499 : ℝ) (-116555800554583114143447928843499 : ℝ) (116555800554583114143447928843499 : ℝ) (22424228649700056026774468675000000 : ℝ) (12365167113468036565705173337500000 : ℝ) ∧
      SweepLaw.Cut a b k (-540854526768349796716300 : ℝ) (154381700068430807420639 : ℝ) (154381700068430807420639 : ℝ) (53609522920493601250000000 : ℝ) (25287687858454475120000000 : ℝ) ∧
      SweepLaw.Cut a b k (-124653978220640836023925 : ℝ) (-135443756355732866707062 : ℝ) (124653978220640836023925 : ℝ) (33448322915656971780000000 : ℝ) (15559631559284500050000000 : ℝ))) →
    ((91/25600 : ℝ) ≤ f → f ≤ (197/51200 : ℝ) →
      (SweepLaw.Cut a b k (71680995859271308497177 : ℝ) (272070111419650955070659 : ℝ) (71680995859271308497177 : ℝ) (37627932757233576985000000 : ℝ) (19180182412669684810000000 : ℝ) ∧
      SweepLaw.Cut a b k (19108211681560448137095460540223 : ℝ) (-19108211681560448137095460540223 : ℝ) (19108211681560448137095460540223 : ℝ) (7503846465361493041367288133000000 : ℝ) (3900298418185256426849641889500000 : ℝ) ∧
      SweepLaw.Cut a b k (-263043872910488868075693 : ℝ) (46160520782299027728799 : ℝ) (46160520782299027728799 : ℝ) (28094370094602148485000000 : ℝ) (13191724145226681775000000 : ℝ) ∧
      SweepLaw.Cut a b k (-414146417265 : ℝ) (-284203079960 : ℝ) (145821942251 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ))) →
    ((197/51200 : ℝ) ≤ f → f ≤ (53/12800 : ℝ) →
      (SweepLaw.Cut a b k (171639220877203274647769 : ℝ) (653121329587079623625310 : ℝ) (171639220877203274647769 : ℝ) (83701790351329287190000000 : ℝ) (41780310988889715160000000 : ℝ) ∧
      SweepLaw.Cut a b k (3704033899381792814162183555831793 : ℝ) (-3704033899381792814162183555831793 : ℝ) (3704033899381792814162183555831793 : ℝ) (940130194210151061135875474370000000 : ℝ) (502920281613313649123045166950000000 : ℝ) ∧
      SweepLaw.Cut a b k (-545395785336942387727352 : ℝ) (97056613556454452080669 : ℝ) (97056613556454452080669 : ℝ) (57062602363811533830000000 : ℝ) (26751506626419305920000000 : ℝ) ∧
      SweepLaw.Cut a b k (-523004609655 : ℝ) (-220239355448 : ℝ) (146536451235 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ))) →
    ((53/12800 : ℝ) ≤ f → f ≤ (227/51200 : ℝ) →
      (SweepLaw.Cut a b k (40410280742370098511142 : ℝ) (150482317772064463939353 : ℝ) (40410280742370098511142 : ℝ) (20773099491117795335000000 : ℝ) (10221717253082506260000000 : ℝ) ∧
      SweepLaw.Cut a b k (2700794196964464061968841946303393 : ℝ) (-2700794196964464061968841946303393 : ℝ) (2700794196964464061968841946303393 : ℝ) (648197684851465550102551250505000000 : ℝ) (343508729265954896310194257695000000 : ℝ) ∧
      SweepLaw.Cut a b k (-245765809535040324311174 : ℝ) (49217318728742162909005 : ℝ) (49217318728742162909005 : ℝ) (27624939012477042290000000 : ℝ) (12920049959643630740000000 : ℝ) ∧
      SweepLaw.Cut a b k (-53976480054810034681474 : ℝ) (-12801713038859251503239 : ℝ) (12801713038859251503239 : ℝ) (6485154384241735330000000 : ℝ) (3021768461833209560000000 : ℝ))) →
    ((227/51200 : ℝ) ≤ f → f ≤ (121/25600 : ℝ) →
      (SweepLaw.Cut a b k (61240312065289151192613 : ℝ) (236044456092229285760572 : ℝ) (61240312065289151192613 : ℝ) (33612124929236219315000000 : ℝ) (16282150338387728570000000 : ℝ) ∧
      SweepLaw.Cut a b k (6501604275291143052219107428633273 : ℝ) (-6501604275291143052219107428633273 : ℝ) (6501604275291143052219107428633273 : ℝ) (1528708984743212564797015290230000000 : ℝ) (814856827271237224307637432770000000 : ℝ) ∧
      SweepLaw.Cut a b k (-7580230789826570277112 : ℝ) (1577280001185742091787 : ℝ) (1577280001185742091787 : ℝ) (838290462135133820000000 : ℝ) (390925779076889435000000 : ℝ) ∧
      SweepLaw.Cut a b k (-54315660663876034063240 : ℝ) (-11276742376637167885387 : ℝ) (11276742376637167885387 : ℝ) (5579242754789522960000000 : ℝ) (2628765604047982325000000 : ℝ))) →
    ((121/25600 : ℝ) ≤ f → f ≤ (499/102400 : ℝ) →
      (SweepLaw.Cut a b k (59207967207963273376939 : ℝ) (296813977006636624052187 : ℝ) (59207967207963273376939 : ℝ) (59492275800105297930000000 : ℝ) (28051411792868300910000000 : ℝ) ∧
      SweepLaw.Cut a b k (364395450666275534817340718902891 : ℝ) (-364395450666275534817340718902891 : ℝ) (364395450666275534817340718902891 : ℝ) (151962229151542859270461606090000000 : ℝ) (79418878033668863818357861990000000 : ℝ) ∧
      SweepLaw.Cut a b k (-734420550352 : ℝ) (119957966428 : ℝ) (80103694511 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-359991577164599771768779 : ℝ) (-37467878434023696545765 : ℝ) (37467878434023696545765 : ℝ) (34081395641488629470000000 : ℝ) (16116861103919768510000000 : ℝ))) →
    ((499/102400 : ℝ) ≤ f → f ≤ (257/51200 : ℝ) →
      (SweepLaw.Cut a b k (13282391351820599227482 : ℝ) (64290645779702924306007 : ℝ) (13282391351820599227482 : ℝ) (13182523251223313950000000 : ℝ) (6210147746917549702000000 : ℝ) ∧
      SweepLaw.Cut a b k (802549491933286966041106937169849 : ℝ) (-802549491933286966041106937169849 : ℝ) (802549491933286966041106937169849 : ℝ) (286847541037436510783842270910000000 : ℝ) (154040213621772904753431551966000000 : ℝ) ∧
      SweepLaw.Cut a b k (-747973022913 : ℝ) (202420284452 : ℝ) (80460948964 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-127487314865703089407271 : ℝ) (-12653646090456040063476 : ℝ) (12653646090456040063476 : ℝ) (11332996923876006540000000 : ℝ) (5396987739518865610000000 : ℝ))) →
    ((257/51200 : ℝ) ≤ f → f ≤ (1043/204800 : ℝ) →
      (SweepLaw.Cut a b k (20285826206576017626279 : ℝ) (162895711101927320665354 : ℝ) (20285826206576017626279 : ℝ) (34884789512461311035000000 : ℝ) (16413801407230961075000000 : ℝ) ∧
      SweepLaw.Cut a b k (446291242343070553795776494243831 : ℝ) (-446291242343070553795776494243831 : ℝ) (446291242343070553795776494243831 : ℝ) (219962447341826253359534032615000000 : ℝ) (118436707046331815245294484415000000 : ℝ) ∧
      SweepLaw.Cut a b k (-751507660276 : ℝ) (266848331423 : ℝ) (46530061711 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-196894557987152254473746 : ℝ) (-10978801001227719439529 : ℝ) (10978801001227719439529 : ℝ) (16996234883349958630000000 : ℝ) (8114663211355994350000000 : ℝ))) →
    ((1043/204800 : ℝ) ≤ f → f ≤ (529/102400 : ℝ) →
      (SweepLaw.Cut a b k (42319634596228847982837 : ℝ) (339150185368767115650842 : ℝ) (42319634596228847982837 : ℝ) (72276781065270770260000000 : ℝ) (33995520838146778000000000 : ℝ) ∧
      SweepLaw.Cut a b k (166590350987588737702308219472187 : ℝ) (-166590350987588737702308219472187 : ℝ) (166590350987588737702308219472187 : ℝ) (70436755226896184573513945855625000 : ℝ) (38985623235594218440676733729375000 : ℝ) ∧
      SweepLaw.Cut a b k (-750531339368 : ℝ) (310723465815 : ℝ) (46708688926 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-402733089193129257951952 : ℝ) (-22045579477376722940031 : ℝ) (22045579477376722940031 : ℝ) (33813386030796988350000000 : ℝ) (16205861719479282460000000 : ℝ))) →
    ((529/102400 : ℝ) ≤ f → f ≤ (4247/819200 : ℝ) →
      (SweepLaw.Cut a b k (18903407179513284319997 : ℝ) (338187412987365467703820 : ℝ) (18903407179513284319997 : ℝ) (73431648117158509090000000 : ℝ) (34515785020993085770000000 : ℝ) ∧
      SweepLaw.Cut a b k (1782230745132748560781768549704329 : ℝ) (-1782230745132748560781768549704329 : ℝ) (1782230745132748560781768549704329 : ℝ) (1101292015513040242852559965960000000 : ℝ) (605245152063380286968920827640000000 : ℝ) ∧
      SweepLaw.Cut a b k (-748525071395 : ℝ) (338428606798 : ℝ) (21171209873 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-134844172329638978196431 : ℝ) (-3292092792701675088556 : ℝ) (3292092792701675088556 : ℝ) (11271292660605174070000000 : ℝ) (5403010897405598640000000 : ℝ))) →
    ((4247/819200 : ℝ) ≤ f → f ≤ (2131/409600 : ℝ) →
      (SweepLaw.Cut a b k (19098956895303358508908 : ℝ) (341689811973167112147971 : ℝ) (19098956895303358508908 : ℝ) (73974822776644167240000000 : ℝ) (34768331423459248860000000 : ℝ) ∧
      SweepLaw.Cut a b k (99424450713456600448859664233649 : ℝ) (-99424450713456600448859664233649 : ℝ) (99424450713456600448859664233649 : ℝ) (58272316942705510009761234690000000 : ℝ) (32307552886495683475727627530000000 : ℝ) ∧
      SweepLaw.Cut a b k (-747417101522 : ℝ) (349559370425 : ℝ) (21215866671 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-196311754013381924388498 : ℝ) (-6047862129445551038877 : ℝ) (6047862129445551038877 : ℝ) (16323373738563744120000000 : ℝ) (7850844347501669440000000 : ℝ))) →
    ((2131/409600 : ℝ) ≤ f → f ≤ (8539/1638400 : ℝ) →
      (SweepLaw.Cut a b k (15113351266755431394815 : ℝ) (342839420704765413795474 : ℝ) (15113351266755431394815 : ℝ) (74324501298804139660000000 : ℝ) (34927976509018247320000000 : ℝ) ∧
      SweepLaw.Cut a b k (330763674563359827174130248159563 : ℝ) (-330763674563359827174130248159563 : ℝ) (330763674563359827174130248159563 : ℝ) (205258224854532579383774787310000000 : ℝ) (114027595695162219832074204298000000 : ℝ) ∧
      SweepLaw.Cut a b k (-746470652606 : ℝ) (357923047525 : ℝ) (16974505773 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-93461000242432087604694 : ℝ) (-2671232351035974576695 : ℝ) (2671232351035974576695 : ℝ) (7747916413507206725000000 : ℝ) (3732440259601198375000000 : ℝ))) →
    ((8539/1638400 : ℝ) ≤ f → f ≤ (17093/3276800 : ℝ) →
      (SweepLaw.Cut a b k (1871720197607615875041 : ℝ) (49061814138654677770657 : ℝ) (1871720197607615875041 : ℝ) (10642235029925083910000000 : ℝ) (5000865294003538730000000 : ℝ) ∧
      SweepLaw.Cut a b k (207363475231123120819598703892719 : ℝ) (-207363475231123120819598703892719 : ℝ) (207363475231123120819598703892719 : ℝ) (157461595813818480473067412420000000 : ℝ) (87420552351221265602265968888000000 : ℝ) ∧
      SweepLaw.Cut a b k (-745960172309 : ℝ) (362109469897 : ℝ) (14853825324 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-36441931000469821515671 : ℝ) (-1001692329173248738225 : ℝ) (1001692329173248738225 : ℝ) (3015928782600761170000000 : ℝ) (1454152870330856590000000 : ℝ))) →
    ((17093/3276800 : ℝ) ≤ f → f ≤ (4277/819200 : ℝ) →
      (SweepLaw.Cut a b k (3284399987582549783269 : ℝ) (86078824782739505612348 : ℝ) (3284399987582549783269 : ℝ) (18655949654073019795000000 : ℝ) (8766397988640677605000000 : ℝ) ∧
      SweepLaw.Cut a b k (171990864614590907615513184948601 : ℝ) (-171990864614590907615513184948601 : ℝ) (171990864614590907615513184948601 : ℝ) (130585284519356857933361459705000000 : ℝ) (72492572633736981575827117705000000 : ℝ) ∧
      SweepLaw.Cut a b k (-745606021176 : ℝ) (364902011810 : ℝ) (14864989473 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-88672987012603803322579 : ℝ) (-2636075572944347610563 : ℝ) (2636075572944347610563 : ℝ) (7324030162871446550000000 : ℝ) (3535593603943402450000000 : ℝ))) →
    ((4277/819200 : ℝ) ≤ f → f ≤ (17123/3276800 : ℝ) →
      (SweepLaw.Cut a b k (13173010505632657423337 : ℝ) (345196670691358294211915 : ℝ) (13173010505632657423337 : ℝ) (74750847839151404480000000 : ℝ) (35124606366651475220000000 : ℝ) ∧
      SweepLaw.Cut a b k (136422750393002537937862244497 : ℝ) (-136422750393002537937862244497 : ℝ) (136422750393002537937862244497 : ℝ) (103576763250563622322105220000000 : ℝ) (57493118596248606892088200000000 : ℝ) ∧
      SweepLaw.Cut a b k (-745240789112 : ℝ) (367695775580 : ℝ) (14876153723 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-40926001025032895303760 : ℝ) (-673048401932413709781 : ℝ) (673048401932413709781 : ℝ) (3346624653905512400000000 : ℝ) (1617543753234097990000000 : ℝ))) →
    ((17123/3276800 : ℝ) ≤ f → f ≤ (8569/1638400 : ℝ) →
      (SweepLaw.Cut a b k (1886895990112472162820 : ℝ) (49439540340166826361367 : ℝ) (1886895990112472162820 : ℝ) (10696684258959004370000000 : ℝ) (5026156979866288010000000 : ℝ) ∧
      SweepLaw.Cut a b k (255488402927404058314760354539429 : ℝ) (-255488402927404058314760354539429 : ℝ) (255488402927404058314760354539429 : ℝ) (193988331800910139942199941675000000 : ℝ) (107665600294196968477966097175000000 : ℝ) ∧
      SweepLaw.Cut a b k (-744864462347 : ℝ) (370490715484 : ℝ) (14887317872 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-13073922439315348696251 : ℝ) (-214395275228532369782 : ℝ) (214395275228532369782 : ℝ) (1066652388344259890000000 : ℝ) (516056603111902270000000 : ℝ))) →
    ((8569/1638400 : ℝ) ≤ f → f ≤ (17153/3276800 : ℝ) →
      (SweepLaw.Cut a b k (13243383398911734225065 : ℝ) (346955603216788705907836 : ℝ) (13243383398911734225065 : ℝ) (75001621529222768230000000 : ℝ) (35241068023899086470000000 : ℝ) ∧
      SweepLaw.Cut a b k (583349924224138314732929554271 : ℝ) (-583349924224138314732929554271 : ℝ) (583349924224138314732929554271 : ℝ) (425747132809977393037274850000000 : ℝ) (236261462648118478703926370000000 : ℝ) ∧
      SweepLaw.Cut a b k (-744477027577 : ℝ) (373286785898 : ℝ) (14898482122 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-251245540665640393138252 : ℝ) (-4108803196801786268719 : ℝ) (4108803196801786268719 : ℝ) (20453184770092462080000000 : ℝ) (9904966053655672620000000 : ℝ))) →
    ((17153/3276800 : ℝ) ≤ f → f ≤ (1073/204800 : ℝ) →
      (SweepLaw.Cut a b k (2213057308432245941809 : ℝ) (57972183687615509489874 : ℝ) (2213057308432245941809 : ℝ) (12520889996251702950000000 : ℝ) (5883085408582749210000000 : ℝ) ∧
      SweepLaw.Cut a b k (232595665305818213766210057559 : ℝ) (-232595665305818213766210057559 : ℝ) (232595665305818213766210057559 : ℝ) (175939930781940771706033686000000 : ℝ) (97620337493274567796460596000000 : ℝ) ∧
      SweepLaw.Cut a b k (-744078471514 : ℝ) (376083940982 : ℝ) (14909646333 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-127039466967763391274772 : ℝ) (-2072084427567514034605 : ℝ) (2072084427567514034605 : ℝ) (10320056643279789595000000 : ℝ) (5002466387088287735000000 : ℝ))) →
    ((1073/204800 : ℝ) ≤ f → f ≤ (17183/3276800 : ℝ) →
      (SweepLaw.Cut a b k (13313152285938225115405 : ℝ) (348709247969272807441156 : ℝ) (13313152285938225115405 : ℝ) (75247942174497892270000000 : ℝ) (35355430745421075010000000 : ℝ) ∧
      SweepLaw.Cut a b k (115883604430038277238383217570981 : ℝ) (-115883604430038277238383217570981 : ℝ) (115883604430038277238383217570981 : ℝ) (88120192366107910622768804858750000 : ℝ) (48886315889659337825671509888750000 : ℝ) ∧
      SweepLaw.Cut a b k (-743668780941 : ℝ) (378882134800 : ℝ) (14920810521 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-256904591057201675749821 : ℝ) (-4179606796054869034273 : ℝ) (4179606796054869034273 : ℝ) (20827178098000051550000000 : ℝ) (10104974082937975630000000 : ℝ))) →
    ((17183/3276800 : ℝ) ≤ f → f ≤ (8599/1638400 : ℝ) →
      (SweepLaw.Cut a b k (3336951957645015072957 : ℝ) (87396002491526827815408 : ℝ) (3336951957645015072957 : ℝ) (18842356291604484370000000 : ℝ) (8852955380809642390000000 : ℝ) ∧
      SweepLaw.Cut a b k (187338095679092732381584525872183 : ℝ) (-187338095679092732381584525872183 : ℝ) (187338095679092732381584525872183 : ℝ) (137140907492554421941263937910000000 : ℝ) (76069562085420513305281781270000000 : ℝ) ∧
      SweepLaw.Cut a b k (-743247943215 : ℝ) (381681321393 : ℝ) (14931974732 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-259722397467008628171879 : ℝ) (-4215116597054826317111 : ℝ) (4215116597054826317111 : ℝ) (21014376387869737410000000 : ℝ) (10205088448392808770000000 : ℝ))) →
    ((8599/1638400 : ℝ) ≤ f → f ≤ (17213/3276800 : ℝ) →
      (SweepLaw.Cut a b k (3345577353578408356383 : ℝ) (87614339237427365573205 : ℝ) (3345577353578408356383 : ℝ) (18872446501779482855000000 : ℝ) (8866920851471498135000000 : ℝ) ∧
      SweepLaw.Cut a b k (116647368623949408925748561530481 : ℝ) (-116647368623949408925748561530481 : ℝ) (116647368623949408925748561530481 : ℝ) (85509255253179792447383143090000000 : ℝ) (47422245096725798393119091570000000 : ℝ) ∧
      SweepLaw.Cut a b k (-742815945431 : ℝ) (384481454646 : ℝ) (14943138881 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-21877686543597613051469 : ℝ) (-354224818078966761101 : ℝ) (354224818078966761101 : ℝ) (1766808776409828760000000 : ℝ) (858772860607289330000000 : ℝ))) →
    ((17213/3276800 : ℝ) ≤ f → f ≤ (4307/819200 : ℝ) →
      (SweepLaw.Cut a b k (6708328104876633904189 : ℝ) (175664629171407951256541 : ℝ) (6708328104876633904189 : ℝ) (37804510897769060390000000 : ℝ) (17761507517840863010000000 : ℝ) ∧
      SweepLaw.Cut a b k (464826264572005288272384310778069 : ℝ) (-464826264572005288272384310778069 : ℝ) (464826264572005288272384310778069 : ℝ) (341250023631622308636499587395000000 : ℝ) (189217799913852976215505863975000000 : ℝ) ∧
      SweepLaw.Cut a b k (-742372775180 : ℝ) (387282488442 : ℝ) (14954303131 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-132667000050215141334767 : ℝ) (-2143175040012188689108 : ℝ) (2143175040012188689108 : ℝ) (10694581028443944340000000 : ℝ) (5202765091068224240000000 : ℝ))) →
    ((4307/819200 : ℝ) ≤ f → f ≤ (8629/1638400 : ℝ) →
      (SweepLaw.Cut a b k (1298179600109563499929 : ℝ) (29442194897112613531175 : ℝ) (1298179600109563499929 : ℝ) (6317409124822208190000000 : ℝ) (2968100820920130330000000 : ℝ) ∧
      SweepLaw.Cut a b k (475115303710494078695406132274733 : ℝ) (-475115303710494078695406132274733 : ℝ) (475115303710494078695406132274733 : ℝ) (345633333464642724809624046895000000 : ℝ) (191989811287330163745351766805000000 : ℝ) ∧
      SweepLaw.Cut a b k (-741687044592 : ℝ) (391485626385 : ℝ) (17108476190 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-16905419390357905624383 : ℝ) (-310596507917466122440 : ℝ) (310596507917466122440 : ℝ) (1357156764836036885000000 : ℝ) (661558439285200690000000 : ℝ))) →
    ((8629/1638400 : ℝ) ≤ f → f ≤ (2161/409600 : ℝ) →
      (SweepLaw.Cut a b k (340283463362754950474 : ℝ) (7718059559268997654571 : ℝ) (340283463362754950474 : ℝ) (1653056422405271425000000 : ℝ) (776623370866246045000000 : ℝ) ∧
      SweepLaw.Cut a b k (471478711403723178315733911430309 : ℝ) (-471478711403723178315733911430309 : ℝ) (471478711403723178315733911430309 : ℝ) (344176380134683802006189299370000000 : ℝ) (191100613053728794982802595590000000 : ℝ) ∧
      SweepLaw.Cut a b k (-740733520547 : ℝ) (397092529889 : ℝ) (17130804589 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-92011721904166195961989 : ℝ) (-1683026861593254152008 : ℝ) (1683026861593254152008 : ℝ) (7363384547198531990000000 : ℝ) (3595282533352792750000000 : ℝ))) →
    ((2161/409600 : ℝ) ≤ f → f ≤ (8659/1638400 : ℝ) →
      (SweepLaw.Cut a b k (3931790784531525429077 : ℝ) (89187186814443645277040 : ℝ) (3931790784531525429077 : ℝ) (19066932434917586290000000 : ℝ) (8957498799531217150000000 : ℝ) ∧
      SweepLaw.Cut a b k (58477017875008586744203661353659 : ℝ) (-58477017875008586744203661353659 : ℝ) (58477017875008586744203661353659 : ℝ) (42855510346556982569311407767500000 : ℝ) (23784004163961271664429276492500000 : ℝ) ∧
      SweepLaw.Cut a b k (-739735091811 : ℝ) (402702200373 : ℝ) (17153132988 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-40221323858404548382635 : ℝ) (-732700255015911915246 : ℝ) (732700255015911915246 : ℝ) (3209465553319535500000000 : ℝ) (1569573160671155840000000 : ℝ))) →
    ((8659/1638400 : ℝ) ≤ f → f ≤ (4337/819200 : ℝ) →
      (SweepLaw.Cut a b k (5266839478301987203218 : ℝ) (119486706157962635539111 : ℝ) (5266839478301987203218 : ℝ) (25496763386618136490000000 : ℝ) (11977719949688112970000000 : ℝ) ∧
      SweepLaw.Cut a b k (941035218905157979381501782690029 : ℝ) (-941035218905157979381501782690029 : ℝ) (941035218905157979381501782690029 : ℝ) (666277683998636103084438609460000000 : ℝ) (369578422593892914564497489720000000 : ℝ) ∧
      SweepLaw.Cut a b k (-738691667969 : ℝ) (408314264677 : ℝ) (17175461387 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-71757028057059429611470 : ℝ) (-1302250938798634838817 : ℝ) (1302250938798634838817 : ℝ) (5710700234647525290000000 : ℝ) (2797104025819351110000000 : ℝ))) →
    ((4337/819200 : ℝ) ≤ f → f ≤ (8689/1638400 : ℝ) →
      (SweepLaw.Cut a b k (15873097011570807085483 : ℝ) (360164611364740200617149 : ℝ) (15873097011570807085483 : ℝ) (76708254774949686740000000 : ℝ) (36034158760539082760000000 : ℝ) ∧
      SweepLaw.Cut a b k (466762171751139568277102330443657 : ℝ) (-466762171751139568277102330443657 : ℝ) (466762171751139568277102330443657 : ℝ) (332126561396014096867267964440000000 : ℝ) (184119586075818085332048974000000000 : ℝ) ∧
      SweepLaw.Cut a b k (-368801580961 : ℝ) (206964174112 : ℝ) (8598894893 : ℝ) (37437730000000 : ℝ) (17405755000000 : ℝ) ∧
      SweepLaw.Cut a b k (-292470803964633753060084 : ℝ) (-5289382463119143568523 : ℝ) (5289382463119143568523 : ℝ) (23219756763235491950000000 : ℝ) (11390046990954973930000000 : ℝ))) →
    ((8689/1638400 : ℝ) ≤ f → f ≤ (17/3200 : ℝ) →
      (SweepLaw.Cut a b k (5314963576259162790691 : ℝ) (120620661920261732658123 : ℝ) (5314963576259162790691 : ℝ) (25640534015277743470000000 : ℝ) (12044327285976914530000000 : ℝ) ∧
      SweepLaw.Cut a b k (925969930626479283684409607482219 : ℝ) (-925969930626479283684409607482219 : ℝ) (925969930626479283684409607482219 : ℝ) (662501632354402491518882072320000000 : ℝ) (367032330799460232208749950420000000 : ℝ) ∧
      SweepLaw.Cut a b k (-736469489524 : ℝ) (419544075445 : ℝ) (17220118185 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-49646074870327350645449 : ℝ) (-895005642885320179302 : ℝ) (895005642885320179302 : ℝ) (3932850528732325460000000 : ℝ) (1931982031655116240000000 : ℝ))) →
    ((17/3200 : ℝ) ≤ f → f ≤ (8719/1638400 : ℝ) →
      (SweepLaw.Cut a b k (8007945774321606846853 : ℝ) (181776001340687408889065 : ℝ) (8007945774321606846853 : ℝ) (38565155394864108515000000 : ℝ) (18114809617453107485000000 : ℝ) ∧
      SweepLaw.Cut a b k (46411045380838731176528666662439 : ℝ) (-46411045380838731176528666662439 : ℝ) (46411045380838731176528666662439 : ℝ) (35555192956702173114926454088750000 : ℝ) (19682842113029298181567556976250000 : ℝ) ∧
      SweepLaw.Cut a b k (-735290570138 : ℝ) (425161069285 : ℝ) (17242446646 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-18952759994750936003935 : ℝ) (-340684614773858925039 : ℝ) (340684614773858925039 : ℝ) (1498426057463763718750000 : ℝ) (737121191333673976250000 : ℝ))) →
    ((8719/1638400 : ℝ) ≤ f → f ≤ (4367/819200 : ℝ) →
      (SweepLaw.Cut a b k (2681015214054277084303 : ℝ) (60872404107759651570582 : ℝ) (2681015214054277084303 : ℝ) (12889060027931201820000000 : ℝ) (6054010191162248160000000 : ℝ) ∧
      SweepLaw.Cut a b k (1802679505564627238592768171483 : ℝ) (-1802679505564627238592768171483 : ℝ) (1802679505564627238592768171483 : ℝ) (1410491755816056642407216584500000 : ℝ) (779880557642669240900580003250000 : ℝ) ∧
      SweepLaw.Cut a b k (-734066326094 : ℝ) (430778951713 : ℝ) (17264775006 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-308573052541337505277669 : ℝ) (-5532138226144870595731 : ℝ) (5532138226144870595731 : ℝ) (24352874650152072750000000 : ℝ) (11996174908930804890000000 : ℝ))) →
    ((4367/819200 : ℝ) ≤ f → f ≤ (2191/409600 : ℝ) →
      (SweepLaw.Cut a b k (20523682683982338541101 : ℝ) (368907694011919115906254 : ℝ) (20523682683982338541101 : ℝ) (77677952999906419910000000 : ℝ) (36485975796010380770000000 : ℝ) ∧
      SweepLaw.Cut a b k (4818494882414490788761981659031 : ℝ) (-4818494882414490788761981659031 : ℝ) (4818494882414490788761981659031 : ℝ) (3422902969945476631702062033125000 : ℝ) (1897391448239329336709999216875000 : ℝ) ∧
      SweepLaw.Cut a b k (-732144814639 : ℝ) (439206611646 : ℝ) (21573121101 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-318334909585305079021698 : ℝ) (-7046841526002588172157 : ℝ) (7046841526002588172157 : ℝ) (25008410306464577670000000 : ℝ) (12357641656229066790000000 : ℝ))) →
    ((2191/409600 : ℝ) ≤ f → f ≤ (4397/819200 : ℝ) →
      (SweepLaw.Cut a b k (10341582552761684954025 : ℝ) (186090330720781780062534 : ℝ) (10341582552761684954025 : ℝ) (39028924142141296835000000 : ℝ) (18330785617552926485000000 : ℝ) ∧
      SweepLaw.Cut a b k (180810249999203463597388960176669 : ℝ) (-180810249999203463597388960176669 : ℝ) (180810249999203463597388960176669 : ℝ) (135168804424334641214720371852500000 : ℝ) (74672195602780316911344013310000000 : ℝ) ∧
      SweepLaw.Cut a b k (-729423497211 : ℝ) (450443052728 : ℝ) (21617777961 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-82182165137322285364166 : ℝ) (-1810558194200941389045 : ℝ) (1810558194200941389045 : ℝ) (6441575508588132777500000 : ℝ) (3190772707778290532500000 : ℝ))) →
    ((4397/819200 : ℝ) ≤ f → f ≤ (1103/204800 : ℝ) →
      (SweepLaw.Cut a b k (1389217773765130308192 : ℝ) (25027909104061973312157 : ℝ) (1389217773765130308192 : ℝ) (5227916664970901738000000 : ℝ) (2455214557335015194000000 : ℝ) ∧
      SweepLaw.Cut a b k (122107013293947401537928824465391 : ℝ) (-122107013293947401537928824465391 : ℝ) (122107013293947401537928824465391 : ℝ) (373248577690957691214693122060000000 : ℝ) (205060979937121272546357581450000000 : ℝ) ∧
      SweepLaw.Cut a b k (-726519650238 : ℝ) (461676186686 : ℝ) (21662434759 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-169475802063449825542941 : ℝ) (-3719319588676205338937 : ℝ) (3719319588676205338937 : ℝ) (13262572718149239710000000 : ℝ) (6584532626335823110000000 : ℝ))) →
    ((1103/204800 : ℝ) ≤ f → f ≤ (559/102400 : ℝ) →
      (SweepLaw.Cut a b k (47807674994843074656361 : ℝ) (389142427207005298884498 : ℝ) (47807674994843074656361 : ℝ) (79514744086226945920000000 : ℝ) (37351573119261452020000000 : ℝ) ∧
      SweepLaw.Cut a b k (28627249058578231199487116039761 : ℝ) (-28627249058578231199487116039761 : ℝ) (28627249058578231199487116039761 : ℝ) (35083870235788263988946749790000000 : ℝ) (19478263290474110391356024736875000 : ℝ) ∧
      SweepLaw.Cut a b k (-143691712103 : ℝ) (97944865552 : ℝ) (9484639582 : ℝ) (14975092000000 : ℝ) (6962302000000 : ℝ) ∧
      SweepLaw.Cut a b k (-374230186642375009949928 : ℝ) (-17139936994762617390817 : ℝ) (17139936994762617390817 : ℝ) (28952296241516149360000000 : ℝ) (14532336887774870300000000 : ℝ))) →
    ((559/102400 : ℝ) ≤ f → f ≤ (287/51200 : ℝ) →
      (SweepLaw.Cut a b k (17086230874726265369083 : ℝ) (82183831398707372462731 : ℝ) (17086230874726265369083 : ℝ) (16269668936618080920000000 : ℝ) (7643164690128409140000000 : ℝ) ∧
      SweepLaw.Cut a b k (434972761818123830246426341210377 : ℝ) (-434972761818123830246426341210377 : ℝ) (434972761818123830246426341210377 : ℝ) (306678150598926048757355987265000000 : ℝ) (167856091219703938099367664550000000 : ℝ) ∧
      SweepLaw.Cut a b k (-694416176524 : ℝ) (556585871103 : ℝ) (81889966831 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-220449643779999689961247 : ℝ) (-16637409775105993774988 : ℝ) (16637409775105993774988 : ℝ) (17108249501986977095000000 : ℝ) (8717634689263799635000000 : ℝ))) →
    ((287/51200 : ℝ) ≤ f → f ≤ (151/25600 : ℝ) →
      (SweepLaw.Cut a b k (40323972379879229155750 : ℝ) (108610121306827425402127 : ℝ) (40323972379879229155750 : ℝ) (20706216998777955720000000 : ℝ) (9728247751942729035000000 : ℝ) ∧
      SweepLaw.Cut a b k (1091543480476978690580093562747581 : ℝ) (-1091543480476978690580093562747581 : ℝ) (1091543480476978690580093562747581 : ℝ) (438300656394106526561326999325000000 : ℝ) (231727835634675037684387079160000000 : ℝ) ∧
      SweepLaw.Cut a b k (-626440297549 : ℝ) (686047821271 : ℝ) (150823504751 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-14548496870647949511358 : ℝ) (-4727765465491828162475 : ℝ) (4727765465491828162475 : ℝ) (3021533208160160460000000 : ℝ) (1550941579507707640000000 : ℝ))) →
    ((151/25600 : ℝ) ≤ f → f ≤ (83/12800 : ℝ) →
      (SweepLaw.Cut a b k (35957817402646940870769 : ℝ) (49262056051386537301031 : ℝ) (35957817402646940870769 : ℝ) (9609547912012700010000000 : ℝ) (4515032206637012220000000 : ℝ) ∧
      SweepLaw.Cut a b k (5000594711044113778122166225593871 : ℝ) (-5000594711044113778122166225593871 : ℝ) (5000594711044113778122166225593871 : ℝ) (1112557356629011272357681176770000000 : ℝ) (574853406585300824965615566900000000 : ℝ) ∧
      SweepLaw.Cut a b k (-414713995037 : ℝ) (908755826679 : ℝ) (288690580676 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-865479314095635476049161748293659 : ℝ) (-865479314095635476049161748293659 : ℝ) (865479314095635476049161748293659 : ℝ) (292069107931153071182626392142500000 : ℝ) (150561311827112427089951610067500000 : ℝ))) →
    ((83/12800 : ℝ) ≤ f → f ≤ (181/25600 : ℝ) →
      (SweepLaw.Cut a b k (16040017165649167105048 : ℝ) (27029938238855485293951 : ℝ) (16040017165649167105048 : ℝ) (4144852415680887810000000 : ℝ) (1939247431409049330000000 : ℝ) ∧
      SweepLaw.Cut a b k (22746095782126640952343 : ℝ) (-13593005434790541921463 : ℝ) (13593005434790541921463 : ℝ) (2867013404272886320000000 : ℝ) (1422611592572179780000000 : ℝ) ∧
      SweepLaw.Cut a b k (-72951720751329603337852 : ℝ) (138319781500479121327845 : ℝ) (72951720751329603337852 : ℝ) (19094393614957920030000000 : ℝ) (9426090569747826810000000 : ℝ) ∧
      SweepLaw.Cut a b k (-449728851513369794940790891088851 : ℝ) (-449728851513369794940790891088851 : ℝ) (449728851513369794940790891088851 : ℝ) (148943586297222175909722178297500000 : ℝ) (77873638270656946310598232205000000 : ℝ))) →
    ((181/25600 : ℝ) ≤ f → f ≤ (49/6400 : ℝ) →
      (SweepLaw.Cut a b k (454028415481 : ℝ) (1023233286322 : ℝ) (291548616387 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (304368918591852774576006 : ℝ) (-123483104268014395807327 : ℝ) (123483104268014395807327 : ℝ) (35014352343808938665000000 : ℝ) (16554014882711991775000000 : ℝ) ∧
      SweepLaw.Cut a b k (-9548190413865309514736343011353 : ℝ) (9548190413865309514736343011353 : ℝ) (9548190413865309514736343011353 : ℝ) (2872432889745600295600715561718750 : ℝ) (1514145888643229400127760379843750 : ℝ) ∧
      SweepLaw.Cut a b k (-705181805213991255568811409925717 : ℝ) (-705181805213991255568811409925717 : ℝ) (705181805213991255568811409925717 : ℝ) (227382169538949159189350828120000000 : ℝ) (122368876644188763692261655385000000 : ℝ))) →
    ((49/6400 : ℝ) ≤ f → f ≤ (211/25600 : ℝ) →
      (SweepLaw.Cut a b k (856466246618 : ℝ) (750811128749 : ℝ) (292977634192 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (279296333380820631989578 : ℝ) (-139035332914658060553343 : ℝ) (139035332914658060553343 : ℝ) (37189101306486699215000000 : ℝ) (17501844113516843675000000 : ℝ) ∧
      SweepLaw.Cut a b k (-1810134625011388440227439375429047 : ℝ) (1810134625011388440227439375429047 : ℝ) (1810134625011388440227439375429047 : ℝ) (680590822220489356101255313140000000 : ℝ) (370902703066355062546517304400000000 : ℝ) ∧
      SweepLaw.Cut a b k (-6451599404245125874834 : ℝ) (-9615770629768136867979 : ℝ) (6451599404245125874834 : ℝ) (1955060387631422927500000 : ℝ) (1035381683874373130000000 : ℝ))) →
    ((211/25600 : ℝ) ≤ f → f ≤ (113/12800 : ℝ) →
      (SweepLaw.Cut a b k (1087815724509 : ℝ) (308547740856 : ℝ) (294406652098 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (27912410702318336752938 : ℝ) (-11833269621593915263831 : ℝ) (11833269621593915263831 : ℝ) (3016837312518311622500000 : ℝ) (1411833346509488540000000 : ℝ) ∧
      SweepLaw.Cut a b k (-685277506887873719369991103498719 : ℝ) (685277506887873719369991103498719 : ℝ) (685277506887873719369991103498719 : ℝ) (298052623287746992498984507380000000 : ℝ) (165450599439693852023692455160000000 : ℝ) ∧
      SweepLaw.Cut a b k (-7455443895936924785721 : ℝ) (-22958578079059954273913 : ℝ) (7455443895936924785721 : ℝ) (2260429987741797812000000 : ℝ) (1203428491703958736000000 : ℝ))) →
    ((113/12800 : ℝ) ≤ f → f ≤ (467/51200 : ℝ) →
      (SweepLaw.Cut a b k (40438008124286429744411 : ℝ) (5026975302521255207399 : ℝ) (5026975302521255207399 : ℝ) (2818455005202417194000000 : ℝ) (1324278514607998521000000 : ℝ) ∧
      SweepLaw.Cut a b k (25569415306426262482963 : ℝ) (-4015171569477193420637 : ℝ) (4015171569477193420637 : ℝ) (1897360971266260810000000 : ℝ) (883199700310470535000000 : ℝ) ∧
      SweepLaw.Cut a b k (-130426568792751103581978591099533 : ℝ) (130426568792751103581978591099533 : ℝ) (130426568792751103581978591099533 : ℝ) (97221814673221084816212373866000000 : ℝ) (53094319807729272748107171060000000 : ℝ) ∧
      SweepLaw.Cut a b k (-825506371043845652798 : ℝ) (-3889633645806043147253 : ℝ) (825506371043845652798 : ℝ) (473842249764517990000000 : ℝ) (239429688621171100000000 : ℝ))) →
    ((467/51200 : ℝ) ≤ f → f ≤ (241/25600 : ℝ) →
      (SweepLaw.Cut a b k (69108980111266052963389 : ℝ) (8261616143884371413919 : ℝ) (8261616143884371413919 : ℝ) (5033488421889323190000000 : ℝ) (2376199888617556625000000 : ℝ) ∧
      SweepLaw.Cut a b k (518659841991 : ℝ) (-158606044235 : ℝ) (79698805973 : ℝ) (37437730000000 : ℝ) (17405755000000 : ℝ) ∧
      SweepLaw.Cut a b k (-236690760682672760539296236635707 : ℝ) (236690760682672760539296236635707 : ℝ) (236690760682672760539296236635707 : ℝ) (78287475211367596160482090600000000 : ℝ) (42725798421568007550996081053000000 : ℝ) ∧
      SweepLaw.Cut a b k (-26515120272675027554706 : ℝ) (-127942647705918648852851 : ℝ) (26515120272675027554706 : ℝ) (13357795257225505650000000 : ℝ) (6466446915783917120000000 : ℝ))) →
    ((241/25600 : ℝ) ≤ f → f ≤ (497/51200 : ℝ) →
      (SweepLaw.Cut a b k (132494280454051547874270 : ℝ) (16112698421167357150447 : ℝ) (16112698421167357150447 : ℝ) (10227730129404690422000000 : ℝ) (4839462981824198500000000 : ℝ) ∧
      SweepLaw.Cut a b k (910025293516 : ℝ) (-537624136895 : ℝ) (160112120868 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-7304094390216480119635675203321 : ℝ) (7304094390216480119635675203321 : ℝ) (7304094390216480119635675203321 : ℝ) (2551947613720057546714129652000000 : ℝ) (1373422042963299949410676105920000 : ℝ) ∧
      SweepLaw.Cut a b k (-133230164927114359399013 : ℝ) (-779318928668109651969461 : ℝ) (133230164927114359399013 : ℝ) (67630486691752084600000000 : ℝ) (31922094495924948220000000 : ℝ))) →
    ((497/51200 : ℝ) ≤ f → f ≤ (1/100 : ℝ) →
      (SweepLaw.Cut a b k (1052923356173314577951231 : ℝ) (140555085105226765924134 : ℝ) (140555085105226765924134 : ℝ) (87533444477131060670000000 : ℝ) (41576639730760201680000000 : ℝ) ∧
      SweepLaw.Cut a b k (731753165342 : ℝ) (-717778820319 : ℝ) (160826629751 : ℝ) (74875460000000 : ℝ) (34811510000000 : ℝ) ∧
      SweepLaw.Cut a b k (-760519359341845289702303800560061 : ℝ) (760519359341845289702303800560061 : ℝ) (760519359341845289702303800560061 : ℝ) (392155445644849003021162161280000000 : ℝ) (209839520001128139241278237130000000 : ℝ) ∧
      SweepLaw.Cut a b k (-30610332797378392081411 : ℝ) (-171271964890157655169677 : ℝ) (30610332797378392081411 : ℝ) (15018781239594771070000000 : ℝ) (7066053681498673240000000 : ℝ))) →
    (102629112427266289691887393655/57013797847581109916037102149 : ℝ) ≤ k

private theorem check53 : claim53 := by
  unfold claim53
  intro f a b k left right r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31 r32 r33 r34 r35 r36 r37 r38 r39 r40 r41 r42 r43 r44 r45 r46 r47 r48 r49 r50 r51 r52
  by_cases h0 : f ≤ (79/102400 : ℝ)
  · exact check0 a b k (r0 left h0)
  have l0 := (lt_of_not_ge h0).le
  by_cases h1 : f ≤ (47/51200 : ℝ)
  · exact check1 a b k (r1 l0 h1)
  have l1 := (lt_of_not_ge h1).le
  by_cases h2 : f ≤ (31/25600 : ℝ)
  · exact check2 a b k (r2 l1 h2)
  have l2 := (lt_of_not_ge h2).le
  by_cases h3 : f ≤ (77/51200 : ℝ)
  · exact check3 a b k (r3 l2 h3)
  have l3 := (lt_of_not_ge h3).le
  by_cases h4 : f ≤ (23/12800 : ℝ)
  · exact check4 a b k (r4 l3 h4)
  have l4 := (lt_of_not_ge h4).le
  by_cases h5 : f ≤ (61/25600 : ℝ)
  · exact check5 a b k (r5 l4 h5)
  have l5 := (lt_of_not_ge h5).le
  by_cases h6 : f ≤ (137/51200 : ℝ)
  · exact check6 a b k (r6 l5 h6)
  have l6 := (lt_of_not_ge h6).le
  by_cases h7 : f ≤ (19/6400 : ℝ)
  · exact check7 a b k (r7 l6 h7)
  have l7 := (lt_of_not_ge h7).le
  by_cases h8 : f ≤ (91/25600 : ℝ)
  · exact check8 a b k (r8 l7 h8)
  have l8 := (lt_of_not_ge h8).le
  by_cases h9 : f ≤ (197/51200 : ℝ)
  · exact check9 a b k (r9 l8 h9)
  have l9 := (lt_of_not_ge h9).le
  by_cases h10 : f ≤ (53/12800 : ℝ)
  · exact check10 a b k (r10 l9 h10)
  have l10 := (lt_of_not_ge h10).le
  by_cases h11 : f ≤ (227/51200 : ℝ)
  · exact check11 a b k (r11 l10 h11)
  have l11 := (lt_of_not_ge h11).le
  by_cases h12 : f ≤ (121/25600 : ℝ)
  · exact check12 a b k (r12 l11 h12)
  have l12 := (lt_of_not_ge h12).le
  by_cases h13 : f ≤ (499/102400 : ℝ)
  · exact check13 a b k (r13 l12 h13)
  have l13 := (lt_of_not_ge h13).le
  by_cases h14 : f ≤ (257/51200 : ℝ)
  · exact check14 a b k (r14 l13 h14)
  have l14 := (lt_of_not_ge h14).le
  by_cases h15 : f ≤ (1043/204800 : ℝ)
  · exact check15 a b k (r15 l14 h15)
  have l15 := (lt_of_not_ge h15).le
  by_cases h16 : f ≤ (529/102400 : ℝ)
  · exact check16 a b k (r16 l15 h16)
  have l16 := (lt_of_not_ge h16).le
  by_cases h17 : f ≤ (4247/819200 : ℝ)
  · exact check17 a b k (r17 l16 h17)
  have l17 := (lt_of_not_ge h17).le
  by_cases h18 : f ≤ (2131/409600 : ℝ)
  · exact check18 a b k (r18 l17 h18)
  have l18 := (lt_of_not_ge h18).le
  by_cases h19 : f ≤ (8539/1638400 : ℝ)
  · exact check19 a b k (r19 l18 h19)
  have l19 := (lt_of_not_ge h19).le
  by_cases h20 : f ≤ (17093/3276800 : ℝ)
  · exact check20 a b k (r20 l19 h20)
  have l20 := (lt_of_not_ge h20).le
  by_cases h21 : f ≤ (4277/819200 : ℝ)
  · exact check21 a b k (r21 l20 h21)
  have l21 := (lt_of_not_ge h21).le
  by_cases h22 : f ≤ (17123/3276800 : ℝ)
  · exact check22 a b k (r22 l21 h22)
  have l22 := (lt_of_not_ge h22).le
  by_cases h23 : f ≤ (8569/1638400 : ℝ)
  · exact check23 a b k (r23 l22 h23)
  have l23 := (lt_of_not_ge h23).le
  by_cases h24 : f ≤ (17153/3276800 : ℝ)
  · exact check24 a b k (r24 l23 h24)
  have l24 := (lt_of_not_ge h24).le
  by_cases h25 : f ≤ (1073/204800 : ℝ)
  · exact check25 a b k (r25 l24 h25)
  have l25 := (lt_of_not_ge h25).le
  by_cases h26 : f ≤ (17183/3276800 : ℝ)
  · exact check26 a b k (r26 l25 h26)
  have l26 := (lt_of_not_ge h26).le
  by_cases h27 : f ≤ (8599/1638400 : ℝ)
  · exact check27 a b k (r27 l26 h27)
  have l27 := (lt_of_not_ge h27).le
  by_cases h28 : f ≤ (17213/3276800 : ℝ)
  · exact check28 a b k (r28 l27 h28)
  have l28 := (lt_of_not_ge h28).le
  by_cases h29 : f ≤ (4307/819200 : ℝ)
  · exact check29 a b k (r29 l28 h29)
  have l29 := (lt_of_not_ge h29).le
  by_cases h30 : f ≤ (8629/1638400 : ℝ)
  · exact check30 a b k (r30 l29 h30)
  have l30 := (lt_of_not_ge h30).le
  by_cases h31 : f ≤ (2161/409600 : ℝ)
  · exact check31 a b k (r31 l30 h31)
  have l31 := (lt_of_not_ge h31).le
  by_cases h32 : f ≤ (8659/1638400 : ℝ)
  · exact check32 a b k (r32 l31 h32)
  have l32 := (lt_of_not_ge h32).le
  by_cases h33 : f ≤ (4337/819200 : ℝ)
  · exact check33 a b k (r33 l32 h33)
  have l33 := (lt_of_not_ge h33).le
  by_cases h34 : f ≤ (8689/1638400 : ℝ)
  · exact check34 a b k (r34 l33 h34)
  have l34 := (lt_of_not_ge h34).le
  by_cases h35 : f ≤ (17/3200 : ℝ)
  · exact check35 a b k (r35 l34 h35)
  have l35 := (lt_of_not_ge h35).le
  by_cases h36 : f ≤ (8719/1638400 : ℝ)
  · exact check36 a b k (r36 l35 h36)
  have l36 := (lt_of_not_ge h36).le
  by_cases h37 : f ≤ (4367/819200 : ℝ)
  · exact check37 a b k (r37 l36 h37)
  have l37 := (lt_of_not_ge h37).le
  by_cases h38 : f ≤ (2191/409600 : ℝ)
  · exact check38 a b k (r38 l37 h38)
  have l38 := (lt_of_not_ge h38).le
  by_cases h39 : f ≤ (4397/819200 : ℝ)
  · exact check39 a b k (r39 l38 h39)
  have l39 := (lt_of_not_ge h39).le
  by_cases h40 : f ≤ (1103/204800 : ℝ)
  · exact check40 a b k (r40 l39 h40)
  have l40 := (lt_of_not_ge h40).le
  by_cases h41 : f ≤ (559/102400 : ℝ)
  · exact check41 a b k (r41 l40 h41)
  have l41 := (lt_of_not_ge h41).le
  by_cases h42 : f ≤ (287/51200 : ℝ)
  · exact check42 a b k (r42 l41 h42)
  have l42 := (lt_of_not_ge h42).le
  by_cases h43 : f ≤ (151/25600 : ℝ)
  · exact check43 a b k (r43 l42 h43)
  have l43 := (lt_of_not_ge h43).le
  by_cases h44 : f ≤ (83/12800 : ℝ)
  · exact check44 a b k (r44 l43 h44)
  have l44 := (lt_of_not_ge h44).le
  by_cases h45 : f ≤ (181/25600 : ℝ)
  · exact check45 a b k (r45 l44 h45)
  have l45 := (lt_of_not_ge h45).le
  by_cases h46 : f ≤ (49/6400 : ℝ)
  · exact check46 a b k (r46 l45 h46)
  have l46 := (lt_of_not_ge h46).le
  by_cases h47 : f ≤ (211/25600 : ℝ)
  · exact check47 a b k (r47 l46 h47)
  have l47 := (lt_of_not_ge h47).le
  by_cases h48 : f ≤ (113/12800 : ℝ)
  · exact check48 a b k (r48 l47 h48)
  have l48 := (lt_of_not_ge h48).le
  by_cases h49 : f ≤ (467/51200 : ℝ)
  · exact check49 a b k (r49 l48 h49)
  have l49 := (lt_of_not_ge h49).le
  by_cases h50 : f ≤ (241/25600 : ℝ)
  · exact check50 a b k (r50 l49 h50)
  have l50 := (lt_of_not_ge h50).le
  by_cases h51 : f ≤ (497/51200 : ℝ)
  · exact check51 a b k (r51 l50 h51)
  have l51 := (lt_of_not_ge h51).le
  exact check52 a b k (r52 l51 right)

def claim54 : Prop :=
  (9/5 : ℝ) < (102629112427266289691887393655/57013797847581109916037102149 : ℝ)

private theorem check54 : claim54 := by
  unfold claim54
  norm_num

theorem constraints : (((((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ ((claim9 ∧ claim10) ∧ (claim11 ∧ claim12)))) ∧ (((claim13 ∧ (claim14 ∧ claim15)) ∧ ((claim16 ∧ claim17) ∧ (claim18 ∧ claim19))) ∧ ((claim20 ∧ (claim21 ∧ claim22)) ∧ ((claim23 ∧ claim24) ∧ (claim25 ∧ claim26))))) ∧ ((((claim27 ∧ (claim28 ∧ claim29)) ∧ ((claim30 ∧ claim31) ∧ (claim32 ∧ claim33))) ∧ ((claim34 ∧ (claim35 ∧ claim36)) ∧ ((claim37 ∧ claim38) ∧ (claim39 ∧ claim40)))) ∧ (((claim41 ∧ (claim42 ∧ claim43)) ∧ ((claim44 ∧ claim45) ∧ (claim46 ∧ claim47))) ∧ ((claim48 ∧ (claim49 ∧ claim50)) ∧ ((claim51 ∧ claim52) ∧ (claim53 ∧ claim54)))))) :=
  ⟨⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨⟨check9, check10⟩, ⟨check11, check12⟩⟩⟩⟩, ⟨⟨⟨check13, ⟨check14, check15⟩⟩, ⟨⟨check16, check17⟩, ⟨check18, check19⟩⟩⟩, ⟨⟨check20, ⟨check21, check22⟩⟩, ⟨⟨check23, check24⟩, ⟨check25, check26⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check27, ⟨check28, check29⟩⟩, ⟨⟨check30, check31⟩, ⟨check32, check33⟩⟩⟩, ⟨⟨check34, ⟨check35, check36⟩⟩, ⟨⟨check37, check38⟩, ⟨check39, check40⟩⟩⟩⟩, ⟨⟨⟨check41, ⟨check42, check43⟩⟩, ⟨⟨check44, check45⟩, ⟨check46, check47⟩⟩⟩, ⟨⟨check48, ⟨check49, check50⟩⟩, ⟨⟨check51, check52⟩, ⟨check53, check54⟩⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms SweepLaw.response
#print axioms SweepLaw.sides
#print axioms SweepLaw.combine
#print axioms SweepLaw.cancel
#print axioms SweepLaw.certified
#print axioms SweepLaw.signs
#print axioms SweepLaw.locked
