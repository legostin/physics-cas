-- Composed exclusions and calibration lower bounds after application of measurement gates.
-- Instrument and model compilation, existence of calibration witnesses and input data are external.
import PhysicsCAS.Hierarchy

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ (f : ℝ → ℝ) (d M : ℝ), HierarchyLaw.Envelope f d M →
    HierarchyLaw.Contrast f (35837/1000 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ) →
    HierarchyLaw.Contrast f (-11607/250 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ) →
    HierarchyLaw.Contrast f (10913/200 : ℝ) (0 : ℝ) (49683/20 : ℝ) (49861/20 : ℝ) →
    (1203798967/99402000 : ℝ) ≤ M

private theorem check0 : claim0 := by
  unfold claim0
  intro f d M  env c0 c1 c2
  rcases le_total 0 d with hd|hd
  · linarith only [hd, (HierarchyLaw.pair env c0).1 hd, (HierarchyLaw.pair env c1).1 hd]
  · linarith only [hd, (HierarchyLaw.pair env c2).2 hd]

def claim1 : Prop :=
  ∀ (f : ℝ → ℝ) (W : ℝ), BudgetLaw.Smooth f W →
      BudgetLaw.Window f (13019/1000 : ℝ) (947/200 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (711/10 : ℝ) (717/10 : ℝ) →
      (1827521/140030100 : ℝ) ≤ W

private theorem check1 : claim1 := by
  unfold claim1
  intro f W s c0
  exact BudgetLaw.across s c0 (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])

def claim2 : Prop :=
  0 ≤ (1203798967/99402000 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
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
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (-11607/250 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ) →
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (10913/200 : ℝ) (0 : ℝ) (49683/20 : ℝ) (49861/20 : ℝ) →
    BudgetLaw.Window (BudgetLaw.reading H x m d) (13019/1000 : ℝ) (947/200 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (711/10 : ℝ) (717/10 : ℝ) →
    False

private theorem check3 : claim3 := by
  unfold claim3
  intro ι instI x v s H a c r m d  hx hv ha hc hr hb ht hs hn hw hf p0 p1 p2 q0
  have am : ∀ y, HierarchyLaw.Envelope (BudgetLaw.reading H x m d) d y → (1203798967/99402000 : ℝ) ≤ y :=
    fun y env => check0 _ d y  env p0 p1 p2
  have bend : ∀ y, BudgetLaw.Smooth (BudgetLaw.reading H x m d) y → (1827521/140030100 : ℝ) ≤ y :=
    fun y smooth => check1 _ y  smooth q0
  exact HierarchyLaw.turn (k := (1278317954617502009175614390133779728629409532056082268982086298395594642902128835977/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) m d hx hv
    ha hc hr hb (by norm_num) ht hs hn hw hf am bend

def claim4 : Prop :=
  1 ≤ (1278317954617502009175614390133779728629409532056082268982086298395594642902128835977/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ) ∧ ((1278317954617502009175614390133779728629409532056082268982086298395594642902128835977/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)=1 ∨ (1+(1278317954617502009175614390133779728629409532056082268982086298395594642902128835977/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)^2)*(110094888281644538051874664757721227092167060071854197/244891351628117599487304687500000000000000000000000000000 : ℝ) ≤ 2*(1278317954617502009175614390133779728629409532056082268982086298395594642902128835977/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)*(1827521/140030100 : ℝ))

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  (110094888281644538051874664757721227092167060071854197/244891351628117599487304687500000000000000000000000000000 : ℝ)*(11110960969263943277/1000000000000000 : ℝ)^2*((1 : ℝ)+(0 : ℝ)*(1278317954617502009175614390133779728629409532056082268982086298395594642902128835977/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)) ≤ 8*3.14159265358979323846^2*(1203798967/99402000 : ℝ)*(1278317954617502009175614390133779728629409532056082268982086298395594642902128835977/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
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
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (-11607/250 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ) →
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (10913/200 : ℝ) (0 : ℝ) (49683/20 : ℝ) (49861/20 : ℝ) →
    BudgetLaw.Window (BudgetLaw.reading H x m d) (13019/1000 : ℝ) (947/200 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (711/10 : ℝ) (717/10 : ℝ) →
    False

private theorem check6 : claim6 := by
  unfold claim6
  intro ι instI x v s H a c r m d  hx hv ha hc hr hb ht hs hn hw hf p0 p1 p2 q0
  have am : ∀ y, HierarchyLaw.Envelope (BudgetLaw.reading H x m d) d y → (1203798967/99402000 : ℝ) ≤ y :=
    fun y env => check0 _ d y  env p0 p1 p2
  have bend : ∀ y, BudgetLaw.Smooth (BudgetLaw.reading H x m d) y → (1827521/140030100 : ℝ) ≤ y :=
    fun y smooth => check1 _ y  smooth q0
  exact HierarchyLaw.turn (k := (715392529685865912787339367595370613957907183215690679363565721915363682277670130707/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) m d hx hv
    ha hc hr hb (by norm_num) ht hs hn hw hf am bend

def claim7 : Prop :=
  1 ≤ (715392529685865912787339367595370613957907183215690679363565721915363682277670130707/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ) ∧ ((715392529685865912787339367595370613957907183215690679363565721915363682277670130707/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)=1 ∨ (1+(715392529685865912787339367595370613957907183215690679363565721915363682277670130707/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)^2)*(110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ) ≤ 2*(715392529685865912787339367595370613957907183215690679363565721915363682277670130707/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)*(1827521/140030100 : ℝ))

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ)*(3110057337544700041/500000000000000 : ℝ)^2*((1 : ℝ)+(0 : ℝ)*(715392529685865912787339367595370613957907183215690679363565721915363682277670130707/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)) ≤ 8*3.14159265358979323846^2*(1203798967/99402000 : ℝ)*(715392529685865912787339367595370613957907183215690679363565721915363682277670130707/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  ∀ (f : ℝ → ℝ) (d M : ℝ) (b0 : ℕ), HierarchyLaw.Envelope f d M →
    (b0 ∉ ([9, 80, 97] : List ℕ) → HierarchyLaw.Contrast f (35837/1000 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ)) →
    (b0 ∉ ([9, 80, 97] : List ℕ) → HierarchyLaw.Contrast f (-11607/250 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ)) →
    (b0 ∉ ([33, 80, 97] : List ℕ) → HierarchyLaw.Contrast f (27553/1000 : ℝ) (0 : ℝ) (2789/10 : ℝ) (1399/5 : ℝ)) →
    (b0 ∉ ([33, 80, 97] : List ℕ) → HierarchyLaw.Contrast f (-11607/250 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ)) →
    (b0 ∉ ([9, 78, 97] : List ℕ) → HierarchyLaw.Contrast f (28939/1000 : ℝ) (0 : ℝ) (2777/10 : ℝ) (2791/10 : ℝ)) →
    (b0 ∉ ([9, 78, 97] : List ℕ) → HierarchyLaw.Contrast f (-26663/500 : ℝ) (0 : ℝ) (-44289/20 : ℝ) (-44119/20 : ℝ)) →
    (b0 ∉ ([9, 80, 96] : List ℕ) → HierarchyLaw.Contrast f (35837/1000 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ)) →
    (b0 ∉ ([9, 80, 96] : List ℕ) → HierarchyLaw.Contrast f (-5541/125 : ℝ) (0 : ℝ) (-40189/20 : ℝ) (-39883/20 : ℝ)) →
    (b0 ∉ ([9, 97] : List ℕ) → HierarchyLaw.Contrast f (10913/200 : ℝ) (0 : ℝ) (49683/20 : ℝ) (49861/20 : ℝ)) →
    (b0 ∉ ([33, 97] : List ℕ) → HierarchyLaw.Contrast f (46281/1000 : ℝ) (0 : ℝ) (48267/20 : ℝ) (48439/20 : ℝ)) →
    (b0 ∉ ([9, 95] : List ℕ) → HierarchyLaw.Contrast f (9893/200 : ℝ) (0 : ℝ) (42643/20 : ℝ) (43041/20 : ℝ)) →
    (916233611/96558000 : ℝ) ≤ M

private theorem check9 : claim9 := by
  unfold claim9
  intro f d M b0 env c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  rcases le_total 0 d with hd|hd
  · have free : (b0 ∉ ([9, 80, 97] : List ℕ)) ∨ (b0 ∉ ([33, 80, 97] : List ℕ)) ∨ (b0 ∉ ([9, 78, 97] : List ℕ)) ∨ (b0 ∉ ([9, 80, 96] : List ℕ)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      omega
    rcases free with h|h|h|h
    · linarith only [hd, (HierarchyLaw.pair env (c0 h)).1 hd, (HierarchyLaw.pair env (c1 h)).1 hd]
    · linarith only [hd, (HierarchyLaw.pair env (c2 h)).1 hd, (HierarchyLaw.pair env (c3 h)).1 hd]
    · linarith only [hd, (HierarchyLaw.pair env (c4 h)).1 hd, (HierarchyLaw.pair env (c5 h)).1 hd]
    · linarith only [hd, (HierarchyLaw.pair env (c6 h)).1 hd, (HierarchyLaw.pair env (c7 h)).1 hd]
  · have free : (b0 ∉ ([9, 97] : List ℕ)) ∨ (b0 ∉ ([33, 97] : List ℕ)) ∨ (b0 ∉ ([9, 95] : List ℕ)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      omega
    rcases free with h|h|h
    · linarith only [hd, (HierarchyLaw.pair env (c8 h)).2 hd]
    · linarith only [hd, (HierarchyLaw.pair env (c9 h)).2 hd]
    · linarith only [hd, (HierarchyLaw.pair env (c10 h)).2 hd]

def claim10 : Prop :=
  ∀ (f : ℝ → ℝ) (W : ℝ) (b0 : ℕ), BudgetLaw.Smooth f W →
      (b0 ∉ ([9, 11, 33] : List ℕ) →
        BudgetLaw.Window f (13019/1000 : ℝ) (947/200 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (711/10 : ℝ) (717/10 : ℝ)) →
      (b0 ∉ ([35, 78, 95] : List ℕ) →
        BudgetLaw.Window f (16681/1000 : ℝ) (-26513/500 : ℝ) (0 : ℝ) (1/2 : ℝ) (771/5 : ℝ) (1547/10 : ℝ) (40173/20 : ℝ) (40553/20 : ℝ)) →
      (26330922/335715536767 : ℝ) ≤ W

private theorem check10 : claim10 := by
  unfold claim10
  intro f W b0 s c0 c1
  have free : (b0 ∉ ([9, 11, 33] : List ℕ)) ∨
      (b0 ∉ ([35, 78, 95] : List ℕ)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    omega
  rcases free with h|h
  · exact BudgetLaw.across s (c0 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c1 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])

def claim11 : Prop :=
  0 ≤ (916233611/96558000 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  1 ≤ (1 : ℝ) ∧ ((1 : ℝ)=1 ∨ (1+(1 : ℝ)^2)*(110094888281644538051874664757721227092167060071854197/244891351628117599487304687500000000000000000000000000000 : ℝ) ≤ 2*(1 : ℝ)*(26330922/335715536767 : ℝ))

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (110094888281644538051874664757721227092167060071854197/244891351628117599487304687500000000000000000000000000000 : ℝ)*(1290942775987137069/1000000000000000 : ℝ)^2*((1 : ℝ)+(0 : ℝ)*(1 : ℝ)) ≤ 8*3.14159265358979323846^2*(916233611/96558000 : ℝ)*(1 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  1 ≤ (1 : ℝ) ∧ ((1 : ℝ)=1 ∨ (1+(1 : ℝ)^2)*(110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ) ≤ 2*(1 : ℝ)*(26330922/335715536767 : ℝ))

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  (110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ)*(966053114734945779/1000000000000000 : ℝ)^2*((1 : ℝ)+(0 : ℝ)*(1 : ℝ)) ≤ 8*3.14159265358979323846^2*(916233611/96558000 : ℝ)*(1 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  ∀ (f : ℝ → ℝ) (d M : ℝ) (b0 b1 : ℕ), HierarchyLaw.Envelope f d M →
    (b0 ∉ ([9, 80, 97] : List ℕ) ∧ b1 ∉ ([9, 80, 97] : List ℕ) → HierarchyLaw.Contrast f (35837/1000 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ)) →
    (b0 ∉ ([9, 80, 97] : List ℕ) ∧ b1 ∉ ([9, 80, 97] : List ℕ) → HierarchyLaw.Contrast f (-11607/250 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ)) →
    (b0 ∉ ([33, 80, 97] : List ℕ) ∧ b1 ∉ ([33, 80, 97] : List ℕ) → HierarchyLaw.Contrast f (27553/1000 : ℝ) (0 : ℝ) (2789/10 : ℝ) (1399/5 : ℝ)) →
    (b0 ∉ ([33, 80, 97] : List ℕ) ∧ b1 ∉ ([33, 80, 97] : List ℕ) → HierarchyLaw.Contrast f (-11607/250 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ)) →
    (b0 ∉ ([35, 80, 97] : List ℕ) ∧ b1 ∉ ([35, 80, 97] : List ℕ) → HierarchyLaw.Contrast f (23579/1000 : ℝ) (0 : ℝ) (2257/10 : ℝ) (453/2 : ℝ)) →
    (b0 ∉ ([35, 80, 97] : List ℕ) ∧ b1 ∉ ([35, 80, 97] : List ℕ) → HierarchyLaw.Contrast f (-11607/250 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ)) →
    (b0 ∉ ([33, 78, 97] : List ℕ) ∧ b1 ∉ ([33, 78, 97] : List ℕ) → HierarchyLaw.Contrast f (4131/200 : ℝ) (0 : ℝ) (2069/10 : ℝ) (208 : ℝ)) →
    (b0 ∉ ([33, 78, 97] : List ℕ) ∧ b1 ∉ ([33, 78, 97] : List ℕ) → HierarchyLaw.Contrast f (-26663/500 : ℝ) (0 : ℝ) (-44289/20 : ℝ) (-44119/20 : ℝ)) →
    (b0 ∉ ([33, 80, 96] : List ℕ) ∧ b1 ∉ ([33, 80, 96] : List ℕ) → HierarchyLaw.Contrast f (27553/1000 : ℝ) (0 : ℝ) (2789/10 : ℝ) (1399/5 : ℝ)) →
    (b0 ∉ ([33, 80, 96] : List ℕ) ∧ b1 ∉ ([33, 80, 96] : List ℕ) → HierarchyLaw.Contrast f (-5541/125 : ℝ) (0 : ℝ) (-40189/20 : ℝ) (-39883/20 : ℝ)) →
    (b0 ∉ ([9, 78, 97] : List ℕ) ∧ b1 ∉ ([9, 78, 97] : List ℕ) → HierarchyLaw.Contrast f (28939/1000 : ℝ) (0 : ℝ) (2777/10 : ℝ) (2791/10 : ℝ)) →
    (b0 ∉ ([9, 78, 97] : List ℕ) ∧ b1 ∉ ([9, 78, 97] : List ℕ) → HierarchyLaw.Contrast f (-26663/500 : ℝ) (0 : ℝ) (-44289/20 : ℝ) (-44119/20 : ℝ)) →
    (b0 ∉ ([9, 77, 97] : List ℕ) ∧ b1 ∉ ([9, 77, 97] : List ℕ) → HierarchyLaw.Contrast f (7121/250 : ℝ) (0 : ℝ) (555/2 : ℝ) (2787/10 : ℝ)) →
    (b0 ∉ ([9, 77, 97] : List ℕ) ∧ b1 ∉ ([9, 77, 97] : List ℕ) → HierarchyLaw.Contrast f (-53781/1000 : ℝ) (0 : ℝ) (-44293/20 : ℝ) (-44127/20 : ℝ)) →
    (b0 ∉ ([9, 78, 96] : List ℕ) ∧ b1 ∉ ([9, 78, 96] : List ℕ) → HierarchyLaw.Contrast f (28939/1000 : ℝ) (0 : ℝ) (2777/10 : ℝ) (2791/10 : ℝ)) →
    (b0 ∉ ([9, 78, 96] : List ℕ) ∧ b1 ∉ ([9, 78, 96] : List ℕ) → HierarchyLaw.Contrast f (-25613/500 : ℝ) (0 : ℝ) (-41629/20 : ℝ) (-41319/20 : ℝ)) →
    (b0 ∉ ([9, 80, 96] : List ℕ) ∧ b1 ∉ ([9, 80, 96] : List ℕ) → HierarchyLaw.Contrast f (35837/1000 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ)) →
    (b0 ∉ ([9, 80, 96] : List ℕ) ∧ b1 ∉ ([9, 80, 96] : List ℕ) → HierarchyLaw.Contrast f (-5541/125 : ℝ) (0 : ℝ) (-40189/20 : ℝ) (-39883/20 : ℝ)) →
    (b0 ∉ ([9, 80, 95] : List ℕ) ∧ b1 ∉ ([9, 80, 95] : List ℕ) → HierarchyLaw.Contrast f (35837/1000 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ)) →
    (b0 ∉ ([9, 80, 95] : List ℕ) ∧ b1 ∉ ([9, 80, 95] : List ℕ) → HierarchyLaw.Contrast f (-5766/125 : ℝ) (0 : ℝ) (-36029/20 : ℝ) (-35643/20 : ℝ)) →
    (b0 ∉ ([9, 97] : List ℕ) ∧ b1 ∉ ([9, 97] : List ℕ) → HierarchyLaw.Contrast f (10913/200 : ℝ) (0 : ℝ) (49683/20 : ℝ) (49861/20 : ℝ)) →
    (b0 ∉ ([33, 97] : List ℕ) ∧ b1 ∉ ([33, 97] : List ℕ) → HierarchyLaw.Contrast f (46281/1000 : ℝ) (0 : ℝ) (48267/20 : ℝ) (48439/20 : ℝ)) →
    (b0 ∉ ([35, 97] : List ℕ) ∧ b1 ∉ ([35, 97] : List ℕ) → HierarchyLaw.Contrast f (42307/1000 : ℝ) (0 : ℝ) (47203/20 : ℝ) (47373/20 : ℝ)) →
    (b0 ∉ ([33, 95] : List ℕ) ∧ b1 ∉ ([33, 95] : List ℕ) → HierarchyLaw.Contrast f (41181/1000 : ℝ) (0 : ℝ) (41227/20 : ℝ) (41619/20 : ℝ)) →
    (b0 ∉ ([9, 95] : List ℕ) ∧ b1 ∉ ([9, 95] : List ℕ) → HierarchyLaw.Contrast f (9893/200 : ℝ) (0 : ℝ) (42643/20 : ℝ) (43041/20 : ℝ)) →
    (b0 ∉ ([9, 96] : List ℕ) ∧ b1 ∉ ([9, 96] : List ℕ) → HierarchyLaw.Contrast f (9053/200 : ℝ) (0 : ℝ) (46883/20 : ℝ) (47201/20 : ℝ)) →
    (137888357/19311600 : ℝ) ≤ M

private theorem check16 : claim16 := by
  unfold claim16
  intro f d M b0 b1 env c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25
  rcases le_total 0 d with hd|hd
  · have free : (b0 ∉ ([9, 80, 97] : List ℕ) ∧ b1 ∉ ([9, 80, 97] : List ℕ)) ∨ (b0 ∉ ([33, 80, 97] : List ℕ) ∧ b1 ∉ ([33, 80, 97] : List ℕ)) ∨ (b0 ∉ ([35, 80, 97] : List ℕ) ∧ b1 ∉ ([35, 80, 97] : List ℕ)) ∨ (b0 ∉ ([33, 78, 97] : List ℕ) ∧ b1 ∉ ([33, 78, 97] : List ℕ)) ∨ (b0 ∉ ([33, 80, 96] : List ℕ) ∧ b1 ∉ ([33, 80, 96] : List ℕ)) ∨ (b0 ∉ ([9, 78, 97] : List ℕ) ∧ b1 ∉ ([9, 78, 97] : List ℕ)) ∨ (b0 ∉ ([9, 77, 97] : List ℕ) ∧ b1 ∉ ([9, 77, 97] : List ℕ)) ∨ (b0 ∉ ([9, 78, 96] : List ℕ) ∧ b1 ∉ ([9, 78, 96] : List ℕ)) ∨ (b0 ∉ ([9, 80, 96] : List ℕ) ∧ b1 ∉ ([9, 80, 96] : List ℕ)) ∨ (b0 ∉ ([9, 80, 95] : List ℕ) ∧ b1 ∉ ([9, 80, 95] : List ℕ)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      omega
    rcases free with h|h|h|h|h|h|h|h|h|h
    · linarith only [hd, (HierarchyLaw.pair env (c0 h)).1 hd, (HierarchyLaw.pair env (c1 h)).1 hd]
    · linarith only [hd, (HierarchyLaw.pair env (c2 h)).1 hd, (HierarchyLaw.pair env (c3 h)).1 hd]
    · linarith only [hd, (HierarchyLaw.pair env (c4 h)).1 hd, (HierarchyLaw.pair env (c5 h)).1 hd]
    · linarith only [hd, (HierarchyLaw.pair env (c6 h)).1 hd, (HierarchyLaw.pair env (c7 h)).1 hd]
    · linarith only [hd, (HierarchyLaw.pair env (c8 h)).1 hd, (HierarchyLaw.pair env (c9 h)).1 hd]
    · linarith only [hd, (HierarchyLaw.pair env (c10 h)).1 hd, (HierarchyLaw.pair env (c11 h)).1 hd]
    · linarith only [hd, (HierarchyLaw.pair env (c12 h)).1 hd, (HierarchyLaw.pair env (c13 h)).1 hd]
    · linarith only [hd, (HierarchyLaw.pair env (c14 h)).1 hd, (HierarchyLaw.pair env (c15 h)).1 hd]
    · linarith only [hd, (HierarchyLaw.pair env (c16 h)).1 hd, (HierarchyLaw.pair env (c17 h)).1 hd]
    · linarith only [hd, (HierarchyLaw.pair env (c18 h)).1 hd, (HierarchyLaw.pair env (c19 h)).1 hd]
  · have free : (b0 ∉ ([9, 97] : List ℕ) ∧ b1 ∉ ([9, 97] : List ℕ)) ∨ (b0 ∉ ([33, 97] : List ℕ) ∧ b1 ∉ ([33, 97] : List ℕ)) ∨ (b0 ∉ ([35, 97] : List ℕ) ∧ b1 ∉ ([35, 97] : List ℕ)) ∨ (b0 ∉ ([33, 95] : List ℕ) ∧ b1 ∉ ([33, 95] : List ℕ)) ∨ (b0 ∉ ([9, 95] : List ℕ) ∧ b1 ∉ ([9, 95] : List ℕ)) ∨ (b0 ∉ ([9, 96] : List ℕ) ∧ b1 ∉ ([9, 96] : List ℕ)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      omega
    rcases free with h|h|h|h|h|h
    · linarith only [hd, (HierarchyLaw.pair env (c20 h)).2 hd]
    · linarith only [hd, (HierarchyLaw.pair env (c21 h)).2 hd]
    · linarith only [hd, (HierarchyLaw.pair env (c22 h)).2 hd]
    · linarith only [hd, (HierarchyLaw.pair env (c23 h)).2 hd]
    · linarith only [hd, (HierarchyLaw.pair env (c24 h)).2 hd]
    · linarith only [hd, (HierarchyLaw.pair env (c25 h)).2 hd]

def claim17 : Prop :=
  ∀ (f : ℝ → ℝ) (W : ℝ) (b0 b1 : ℕ), BudgetLaw.Smooth f W →
      (b0 ∉ ([11, 33, 62] : List ℕ) ∧ b1 ∉ ([11, 33, 62] : List ℕ) →
        BudgetLaw.Window (fun t => -f t) (947/200 : ℝ) (3401/1000 : ℝ) (0 : ℝ) (1/5 : ℝ) (123/5 : ℝ) (126/5 : ℝ) (161 : ℝ) (808/5 : ℝ)) →
      (b0 ∉ ([35, 78, 96] : List ℕ) ∧ b1 ∉ ([35, 78, 96] : List ℕ) →
        BudgetLaw.Window f (16681/1000 : ℝ) (-25613/500 : ℝ) (0 : ℝ) (1/2 : ℝ) (771/5 : ℝ) (1547/10 : ℝ) (44413/20 : ℝ) (44713/20 : ℝ)) →
      (b0 ∉ ([9, 80, 95] : List ℕ) ∧ b1 ∉ ([9, 80, 95] : List ℕ) →
        BudgetLaw.Window f (35837/1000 : ℝ) (-5766/125 : ℝ) (0 : ℝ) (9/10 : ℝ) (1753/5 : ℝ) (3509/10 : ℝ) (42661/20 : ℝ) (43041/20 : ℝ)) →
      (1934459894/27202924969935 : ℝ) ≤ W

private theorem check17 : claim17 := by
  unfold claim17
  intro f W b0 b1 s c0 c1 c2
  have free : (b0 ∉ ([11, 33, 62] : List ℕ) ∧ b1 ∉ ([11, 33, 62] : List ℕ)) ∨
      (b0 ∉ ([35, 78, 96] : List ℕ) ∧ b1 ∉ ([35, 78, 96] : List ℕ)) ∨
      (b0 ∉ ([9, 80, 95] : List ℕ) ∧ b1 ∉ ([9, 80, 95] : List ℕ)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    omega
  rcases free with h|h|h
  · exact BudgetLaw.across (BudgetLaw.reverse s) (c0 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c1 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c2 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])

def claim18 : Prop :=
  0 ≤ (137888357/19311600 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  1 ≤ (1 : ℝ) ∧ ((1 : ℝ)=1 ∨ (1+(1 : ℝ)^2)*(110094888281644538051874664757721227092167060071854197/244891351628117599487304687500000000000000000000000000000 : ℝ) ≤ 2*(1 : ℝ)*(1934459894/27202924969935 : ℝ))

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  (110094888281644538051874664757721227092167060071854197/244891351628117599487304687500000000000000000000000000000 : ℝ)*(111983150721510797/100000000000000 : ℝ)^2*((1 : ℝ)+(0 : ℝ)*(1 : ℝ)) ≤ 8*3.14159265358979323846^2*(137888357/19311600 : ℝ)*(1 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  1 ≤ (1 : ℝ) ∧ ((1 : ℝ)=1 ∨ (1+(1 : ℝ)^2)*(110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ) ≤ 2*(1 : ℝ)*(1934459894/27202924969935 : ℝ))

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  (110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ)*(167601033236544199/200000000000000 : ℝ)^2*((1 : ℝ)+(0 : ℝ)*(1 : ℝ)) ≤ 8*3.14159265358979323846^2*(137888357/19311600 : ℝ)*(1 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  ∀ (f : ℝ → ℝ) (d J : ℝ), 0 ≤ J → HierarchyLaw.Envelope f d (357536280553370250112156375927156699534927133344642126074570783574921295726987287464079127672767724803262339990863872000000000000000000000000/101242303407604199874698493277919373152209309337843328468713188564970649550854212503494023243186298081441223629469156877727574118327602612879 : ℝ) →
    HierarchyLaw.Contrast f (35837/1000 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ) →
    HierarchyLaw.Contrast f (-11607/250 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ) →
    HierarchyLaw.Contrast f (10913/200 : ℝ) (0 : ℝ) (49683/20 : ℝ) (49861/20 : ℝ) →
    False

private theorem check23 : claim23 := by
  unfold claim23
  intro f d J hj env c0 c1 c2
  rcases le_total 0 d with hd|hd
  · linarith only [hj, hd, (HierarchyLaw.pair env c0).1 hd, (HierarchyLaw.pair env c1).1 hd]
  · linarith only [hj, hd, (HierarchyLaw.pair env c2).2 hd]

def claim24 : Prop :=
  ∀ (f : ℝ → ℝ) (d J : ℝ), 0 ≤ J → HierarchyLaw.Envelope f d (4469203506917128126401954699089458744186589166808026575932134794686516196587341093300989095909596560040779249885798400000000000000000000000000/396611743573321485252290508049071173192790541659352739274103612170170536955455650280610812101825943078324726278151986892881920848669334339123 : ℝ) →
    HierarchyLaw.Contrast f (35837/1000 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ) →
    HierarchyLaw.Contrast f (-11607/250 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ) →
    HierarchyLaw.Contrast f (10913/200 : ℝ) (0 : ℝ) (49683/20 : ℝ) (49861/20 : ℝ) →
    False

private theorem check24 : claim24 := by
  unfold claim24
  intro f d J hj env c0 c1 c2
  rcases le_total 0 d with hd|hd
  · linarith only [hj, hd, (HierarchyLaw.pair env c0).1 hd, (HierarchyLaw.pair env c1).1 hd]
  · linarith only [hj, hd, (HierarchyLaw.pair env c2).2 hd]

theorem constraints : ((((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ (claim9 ∧ (claim10 ∧ claim11)))) ∧ (((claim12 ∧ (claim13 ∧ claim14)) ∧ (claim15 ∧ (claim16 ∧ claim17))) ∧ ((claim18 ∧ (claim19 ∧ claim20)) ∧ ((claim21 ∧ claim22) ∧ (claim23 ∧ claim24))))) :=
  ⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨check9, ⟨check10, check11⟩⟩⟩⟩, ⟨⟨⟨check12, ⟨check13, check14⟩⟩, ⟨check15, ⟨check16, check17⟩⟩⟩, ⟨⟨check18, ⟨check19, check20⟩⟩, ⟨⟨check21, check22⟩, ⟨check23, check24⟩⟩⟩⟩⟩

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
