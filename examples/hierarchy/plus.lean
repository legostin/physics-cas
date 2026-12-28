-- Composed exclusions and calibration lower bounds after application of measurement gates.
-- Instrument and model compilation, existence of calibration witnesses and input data are external.
import PhysicsCAS.Hierarchy

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ (f : ℝ → ℝ) (d J A : ℝ), 0 ≤ d → HierarchyLaw.Envelope f d A →
    HierarchyLaw.Contrast f (35837/1000 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ) →
    HierarchyLaw.Contrast f (-21739/500 : ℝ) J (-49129/20 : ℝ) (-46683/20 : ℝ) →
    (1367850067/53701000 : ℝ)-(7018/53701 : ℝ)*J ≤ 2*A

private theorem check0 : claim0 := by
  unfold claim0
  intro f d J A hd env c0 c1
  linarith only [hd, (HierarchyLaw.pair env c0).1 hd, (HierarchyLaw.pair env c1).1 hd]

def claim1 : Prop :=
  ∀ (f : ℝ → ℝ) (d J A : ℝ), 0 ≤ d → HierarchyLaw.Envelope f d A →
    HierarchyLaw.Contrast f (13019/1000 : ℝ) (0 : ℝ) (228/5 : ℝ) (467/10 : ℝ) →
    HierarchyLaw.Contrast f (-8287/125 : ℝ) J (-55211/20 : ℝ) (-52767/20 : ℝ) →
    (625053109/53701000 : ℝ)-(934/53701 : ℝ)*J ≤ 2*A

private theorem check1 : claim1 := by
  unfold claim1
  intro f d J A hd env c0 c1
  linarith only [hd, (HierarchyLaw.pair env c0).1 hd, (HierarchyLaw.pair env c1).1 hd]

def claim2 : Prop :=
  ∀ (f : ℝ → ℝ) (d J A : ℝ), 0 ≤ d → HierarchyLaw.Envelope f d A →
    HierarchyLaw.Contrast f (13019/1000 : ℝ) (0 : ℝ) (228/5 : ℝ) (467/10 : ℝ) →
    HierarchyLaw.Contrast f (761/1000 : ℝ) (0 : ℝ) (-392/5 : ℝ) (-777/10 : ℝ) →
    (209423/24880 : ℝ)-(0 : ℝ)*J ≤ 2*A

private theorem check2 : claim2 := by
  unfold claim2
  intro f d J A hd env c0 c1
  linarith only [hd, (HierarchyLaw.pair env c0).1 hd, (HierarchyLaw.pair env c1).1 hd]

def claim3 : Prop :=
  ∀ (f : ℝ → ℝ) (d J A : ℝ), d ≤ 0 → HierarchyLaw.Envelope f d A →
    HierarchyLaw.Contrast f (10913/200 : ℝ) J (49683/20 : ℝ) (49861/20 : ℝ) →
    (10913/200 : ℝ)-(1 : ℝ)*J ≤ 2*A

private theorem check3 : claim3 := by
  unfold claim3
  intro f d J A hd env c0
  linarith only [hd, (HierarchyLaw.pair env c0).2 hd]

def claim4 : Prop :=
  ∀ (f : ℝ → ℝ) (d J A : ℝ), d ≤ 0 → HierarchyLaw.Envelope f d A →
    HierarchyLaw.Contrast f (35837/1000 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ) →
    (35837/1000 : ℝ)-(0 : ℝ)*J ≤ 2*A

private theorem check4 : claim4 := by
  unfold claim4
  intro f d J A hd env c0
  linarith only [hd, (HierarchyLaw.pair env c0).2 hd]

def claim5 : Prop :=
  ∀ (f : ℝ → ℝ) (d M : ℝ), HierarchyLaw.Envelope f d M →
    HierarchyLaw.Contrast f (35837/1000 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ) →
    HierarchyLaw.Contrast f (-21739/500 : ℝ) (0 : ℝ) (-49129/20 : ℝ) (-46683/20 : ℝ) →
    HierarchyLaw.Contrast f (10913/200 : ℝ) (0 : ℝ) (49683/20 : ℝ) (49861/20 : ℝ) →
    (1367850067/107402000 : ℝ) ≤ M

private theorem check5 : claim5 := by
  unfold claim5
  intro f d M  env c0 c1 c2
  rcases le_total 0 d with hd|hd
  · linarith only [hd, (HierarchyLaw.pair env c0).1 hd, (HierarchyLaw.pair env c1).1 hd]
  · linarith only [hd, (HierarchyLaw.pair env c2).2 hd]

def claim6 : Prop :=
  ∀ (f : ℝ → ℝ) (W : ℝ), BudgetLaw.Smooth f W →
      BudgetLaw.Window f (13019/1000 : ℝ) (947/200 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (711/10 : ℝ) (717/10 : ℝ) →
      (1827521/140030100 : ℝ) ≤ W

private theorem check6 : claim6 := by
  unfold claim6
  intro f W s c0
  exact BudgetLaw.across s c0 (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])

def claim7 : Prop :=
  0 ≤ (1367850067/107402000 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  ∀ (ι : Type) [Fintype ι] (x v : ℝ → ι → ℝ) (s : ι → ℝ) (H : ι → ι → ℝ) (a c r m d : ℝ),
    (∀ t i, HasDerivAt (fun z => x z i) (v t i) t) →
    (∀ t i, HasDerivAt (fun z => v z i) (-s i*x t i) t) →
    0 < a →
    a ≤ c →
    1 ≤ r →
    r*a ≤ (1 : ℝ)*c →
    2*Real.pi ≤ a*(6000 : ℝ) →
    (∀ i, a^2 ≤ s i ∧ s i ≤ (r*a)^2) →
    BudgetLaw.Bounded H (14/25 : ℝ) →
    (∀ t, BudgetLaw.norm2 (v t)+BudgetLaw.stored s (x t) ≤ (110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ)) →
    (∀ t, HierarchyLaw.Split H (x t) a c (14/25 : ℝ) (110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ) (0 : ℝ)) →
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (35837/1000 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ) →
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (-21739/500 : ℝ) (0 : ℝ) (-49129/20 : ℝ) (-46683/20 : ℝ) →
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (10913/200 : ℝ) (0 : ℝ) (49683/20 : ℝ) (49861/20 : ℝ) →
    BudgetLaw.Window (BudgetLaw.reading H x m d) (13019/1000 : ℝ) (947/200 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (711/10 : ℝ) (717/10 : ℝ) →
    False

private theorem check8 : claim8 := by
  unfold claim8
  intro ι instI x v s H a c r m d  hx hv ha hc hr hb ht hs hn hw hf p0 p1 p2 q0
  have am : ∀ y, HierarchyLaw.Envelope (BudgetLaw.reading H x m d) d y → (1367850067/107402000 : ℝ) ≤ y :=
    fun y env => check5 _ d y  env p0 p1 p2
  have bend : ∀ y, BudgetLaw.Smooth (BudgetLaw.reading H x m d) y → (1827521/140030100 : ℝ) ≤ y :=
    fun y smooth => check6 _ y  smooth q0
  exact HierarchyLaw.turn (k := (1278317954617502009175614390133779728629409532056082268982086298395594642902128835977/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) m d hx hv
    ha hc hr hb (by norm_num) ht hs hn hw hf am bend

def claim9 : Prop :=
  1 ≤ (1278317954617502009175614390133779728629409532056082268982086298395594642902128835977/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ) ∧ ((1278317954617502009175614390133779728629409532056082268982086298395594642902128835977/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)=1 ∨ (1+(1278317954617502009175614390133779728629409532056082268982086298395594642902128835977/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)^2)*(110094888281644538051874664757721227092167060071854197/244891351628117599487304687500000000000000000000000000000 : ℝ) ≤ 2*(1278317954617502009175614390133779728629409532056082268982086298395594642902128835977/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)*(1827521/140030100 : ℝ))

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (110094888281644538051874664757721227092167060071854197/244891351628117599487304687500000000000000000000000000000 : ℝ)*(11394237401099521689/1000000000000000 : ℝ)^2*((1 : ℝ)+(0 : ℝ)*(1278317954617502009175614390133779728629409532056082268982086298395594642902128835977/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)) ≤ 8*3.14159265358979323846^2*(1367850067/107402000 : ℝ)*(1278317954617502009175614390133779728629409532056082268982086298395594642902128835977/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  ∀ (ι : Type) [Fintype ι] (x v : ℝ → ι → ℝ) (s : ι → ℝ) (H : ι → ι → ℝ) (a c r m d : ℝ),
    (∀ t i, HasDerivAt (fun z => x z i) (v t i) t) →
    (∀ t i, HasDerivAt (fun z => v z i) (-s i*x t i) t) →
    0 < a →
    a ≤ c →
    1 ≤ r →
    r*a ≤ (1 : ℝ)*c →
    2*Real.pi ≤ a*(6000 : ℝ) →
    (∀ i, a^2 ≤ s i ∧ s i ≤ (r*a)^2) →
    BudgetLaw.Bounded H (1 : ℝ) →
    (∀ t, BudgetLaw.norm2 (v t)+BudgetLaw.stored s (x t) ≤ (110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ)) →
    (∀ t, HierarchyLaw.Split H (x t) a c (1 : ℝ) (110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ) (0 : ℝ)) →
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (35837/1000 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ) →
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (-21739/500 : ℝ) (0 : ℝ) (-49129/20 : ℝ) (-46683/20 : ℝ) →
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (10913/200 : ℝ) (0 : ℝ) (49683/20 : ℝ) (49861/20 : ℝ) →
    BudgetLaw.Window (BudgetLaw.reading H x m d) (13019/1000 : ℝ) (947/200 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (711/10 : ℝ) (717/10 : ℝ) →
    False

private theorem check11 : claim11 := by
  unfold claim11
  intro ι instI x v s H a c r m d  hx hv ha hc hr hb ht hs hn hw hf p0 p1 p2 q0
  have am : ∀ y, HierarchyLaw.Envelope (BudgetLaw.reading H x m d) d y → (1367850067/107402000 : ℝ) ≤ y :=
    fun y env => check5 _ d y  env p0 p1 p2
  have bend : ∀ y, BudgetLaw.Smooth (BudgetLaw.reading H x m d) y → (1827521/140030100 : ℝ) ≤ y :=
    fun y smooth => check6 _ y  smooth q0
  exact HierarchyLaw.turn (k := (715392529685865912787339367595370613957907183215690679363565721915363682277670130707/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) m d hx hv
    ha hc hr hb (by norm_num) ht hs hn hw hf am bend

def claim12 : Prop :=
  1 ≤ (715392529685865912787339367595370613957907183215690679363565721915363682277670130707/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ) ∧ ((715392529685865912787339367595370613957907183215690679363565721915363682277670130707/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)=1 ∨ (1+(715392529685865912787339367595370613957907183215690679363565721915363682277670130707/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)^2)*(110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ) ≤ 2*(715392529685865912787339367595370613957907183215690679363565721915363682277670130707/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)*(1827521/140030100 : ℝ))

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ)*(39866861800977241/6250000000000 : ℝ)^2*((1 : ℝ)+(0 : ℝ)*(715392529685865912787339367595370613957907183215690679363565721915363682277670130707/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)) ≤ 8*3.14159265358979323846^2*(1367850067/107402000 : ℝ)*(715392529685865912787339367595370613957907183215690679363565721915363682277670130707/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  ∀ (f : ℝ → ℝ) (d J : ℝ), 0 ≤ J → HierarchyLaw.Envelope f d (357536280553370250112156375927156699534927133344642126074570783574921295726987287464079127672767724803262339990863872000000000000000000000000/101242303407604199874698493277919373152209309337843328468713188564970649550854212503494023243186298081441223629469156877727574118327602612879 : ℝ) →
    HierarchyLaw.Contrast f (13019/1000 : ℝ) (0 : ℝ) (228/5 : ℝ) (467/10 : ℝ) →
    HierarchyLaw.Contrast f (761/1000 : ℝ) (0 : ℝ) (-392/5 : ℝ) (-777/10 : ℝ) →
    HierarchyLaw.Contrast f (35837/1000 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ) →
    False

private theorem check14 : claim14 := by
  unfold claim14
  intro f d J hj env c0 c1 c2
  rcases le_total 0 d with hd|hd
  · linarith only [hj, hd, (HierarchyLaw.pair env c0).1 hd, (HierarchyLaw.pair env c1).1 hd]
  · linarith only [hj, hd, (HierarchyLaw.pair env c2).2 hd]

def claim15 : Prop :=
  ∀ (f : ℝ → ℝ) (d J : ℝ), 0 ≤ J → HierarchyLaw.Envelope f d (4469203506917128126401954699089458744186589166808026575932134794686516196587341093300989095909596560040779249885798400000000000000000000000000/396611743573321485252290508049071173192790541659352739274103612170170536955455650280610812101825943078324726278151986892881920848669334339123 : ℝ) →
    HierarchyLaw.Contrast f (35837/1000 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ) →
    HierarchyLaw.Contrast f (-21739/500 : ℝ) J (-49129/20 : ℝ) (-46683/20 : ℝ) →
    HierarchyLaw.Contrast f (35837/1000 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ) →
    (5682182269985565271187485886070908681490826966563296844041183277544415620915670831740839750502230665502262735553848740982877932358276894237708751931/253038292399779107590961344135307408497000365578667047656878104564568802577580704879029698120964951683971175365460967637658665501451035308360474000 : ℝ) ≤ J

private theorem check15 : claim15 := by
  unfold claim15
  intro f d J hj env c0 c1 c2
  rcases le_total 0 d with hd|hd
  · linarith only [hj, hd, (HierarchyLaw.pair env c0).1 hd, (HierarchyLaw.pair env c1).1 hd]
  · linarith only [hj, hd, (HierarchyLaw.pair env c2).2 hd]

theorem constraints : ((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ claim7))) ∧ (((claim8 ∧ claim9) ∧ (claim10 ∧ claim11)) ∧ ((claim12 ∧ claim13) ∧ (claim14 ∧ claim15)))) :=
  ⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, check7⟩⟩⟩, ⟨⟨⟨check8, check9⟩, ⟨check10, check11⟩⟩, ⟨⟨check12, check13⟩, ⟨check14, check15⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms HierarchyLaw.pair
#print axioms HierarchyLaw.nonnegative
#print axioms HierarchyLaw.scale
#print axioms HierarchyLaw.cross
#print axioms HierarchyLaw.expand
#print axioms HierarchyLaw.amplitude
#print axioms HierarchyLaw.ratio
#print axioms HierarchyLaw.necessary
#print axioms HierarchyLaw.oscillator
#print axioms HierarchyLaw.combined
#print axioms HierarchyLaw.blocks
#print axioms HierarchyLaw.turn
#print axioms HierarchyLaw.flat
#print axioms HierarchyLaw.zero
#print axioms BudgetLaw.harmonicFamily
#print axioms BudgetLaw.across
