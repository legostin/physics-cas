-- Composed exclusions and calibration lower bounds after application of measurement gates.
-- Instrument and model compilation, existence of calibration witnesses and input data are external.
import PhysicsCAS.Hierarchy

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ (f : ℝ → ℝ) (d M : ℝ), HierarchyLaw.Envelope f d M →
    HierarchyLaw.Contrast f (57697/1250 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ) →
    HierarchyLaw.Contrast f (-20051/500 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ) →
    HierarchyLaw.Contrast f (153299/2500 : ℝ) (0 : ℝ) (49683/20 : ℝ) (49861/20 : ℝ) →
    (175907188/10354375 : ℝ) ≤ M

private theorem check0 : claim0 := by
  unfold claim0
  intro f d M  env c0 c1 c2
  rcases le_total 0 d with hd|hd
  · linarith only [hd, (HierarchyLaw.pair env c0).1 hd, (HierarchyLaw.pair env c1).1 hd]
  · linarith only [hd, (HierarchyLaw.pair env c2).2 hd]

def claim1 : Prop :=
  ∀ (f : ℝ → ℝ) (W : ℝ), BudgetLaw.Smooth f W →
      BudgetLaw.Window f (60827/2500 : ℝ) (7741/2500 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (537/10 : ℝ) (541/10 : ℝ) →
      (8222417/238986750 : ℝ) ≤ W

private theorem check1 : claim1 := by
  unfold claim1
  intro f W s c0
  exact BudgetLaw.across s c0 (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])

def claim2 : Prop :=
  0 ≤ (175907188/10354375 : ℝ)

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
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (57697/1250 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ) →
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (-20051/500 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ) →
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (153299/2500 : ℝ) (0 : ℝ) (49683/20 : ℝ) (49861/20 : ℝ) →
    BudgetLaw.Window (BudgetLaw.reading H x m d) (60827/2500 : ℝ) (7741/2500 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (537/10 : ℝ) (541/10 : ℝ) →
    False

private theorem check3 : claim3 := by
  unfold claim3
  intro ι instI x v s H a c r m d  hx hv ha hc hr hb ht hs hn hw hf p0 p1 p2 q0
  have am : ∀ y, HierarchyLaw.Envelope (BudgetLaw.reading H x m d) d y → (175907188/10354375 : ℝ) ≤ y :=
    fun y env => check0 _ d y  env p0 p1 p2
  have bend : ∀ y, BudgetLaw.Smooth (BudgetLaw.reading H x m d) y → (8222417/238986750 : ℝ) ≤ y :=
    fun y smooth => check1 _ y  smooth q0
  exact HierarchyLaw.turn (k := (16108102867918942276261365621474978107566428866382470727351126133300492068500892925447/105244878168173251217075430151149333875075824574508804059559000000000000000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) m d hx hv
    ha hc hr hb (by norm_num) ht hs hn hw hf am bend

def claim4 : Prop :=
  1 ≤ (16108102867918942276261365621474978107566428866382470727351126133300492068500892925447/105244878168173251217075430151149333875075824574508804059559000000000000000000000000 : ℝ) ∧ ((16108102867918942276261365621474978107566428866382470727351126133300492068500892925447/105244878168173251217075430151149333875075824574508804059559000000000000000000000000 : ℝ)=1 ∨ (1+(16108102867918942276261365621474978107566428866382470727351126133300492068500892925447/105244878168173251217075430151149333875075824574508804059559000000000000000000000000 : ℝ)^2)*(110094888281644538051874664757721227092167060071854197/244891351628117599487304687500000000000000000000000000000 : ℝ) ≤ 2*(16108102867918942276261365621474978107566428866382470727351126133300492068500892925447/105244878168173251217075430151149333875075824574508804059559000000000000000000000000 : ℝ)*(8222417/238986750 : ℝ))

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  (110094888281644538051874664757721227092167060071854197/244891351628117599487304687500000000000000000000000000000 : ℝ)*(4273951298065638991/200000000000000 : ℝ)^2*((1 : ℝ)+(0 : ℝ)*(16108102867918942276261365621474978107566428866382470727351126133300492068500892925447/105244878168173251217075430151149333875075824574508804059559000000000000000000000000 : ℝ)) ≤ 8*3.14159265358979323846^2*(175907188/10354375 : ℝ)*(16108102867918942276261365621474978107566428866382470727351126133300492068500892925447/105244878168173251217075430151149333875075824574508804059559000000000000000000000000 : ℝ)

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
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (57697/1250 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ) →
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (-20051/500 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ) →
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (153299/2500 : ℝ) (0 : ℝ) (49683/20 : ℝ) (49861/20 : ℝ) →
    BudgetLaw.Window (BudgetLaw.reading H x m d) (60827/2500 : ℝ) (7741/2500 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (537/10 : ℝ) (541/10 : ℝ) →
    False

private theorem check6 : claim6 := by
  unfold claim6
  intro ι instI x v s H a c r m d  hx hv ha hc hr hb ht hs hn hw hf p0 p1 p2 q0
  have am : ∀ y, HierarchyLaw.Envelope (BudgetLaw.reading H x m d) d y → (175907188/10354375 : ℝ) ≤ y :=
    fun y env => check0 _ d y  env p0 p1 p2
  have bend : ∀ y, BudgetLaw.Smooth (BudgetLaw.reading H x m d) y → (8222417/238986750 : ℝ) ≤ y :=
    fun y smooth => check1 _ y  smooth q0
  exact HierarchyLaw.turn (k := (2254923662016414154606900507279770057674287832663477051276985559444144894804474706753/26311219542043312804268857537787333468768956143627201014889750000000000000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) m d hx hv
    ha hc hr hb (by norm_num) ht hs hn hw hf am bend

def claim7 : Prop :=
  1 ≤ (2254923662016414154606900507279770057674287832663477051276985559444144894804474706753/26311219542043312804268857537787333468768956143627201014889750000000000000000000000 : ℝ) ∧ ((2254923662016414154606900507279770057674287832663477051276985559444144894804474706753/26311219542043312804268857537787333468768956143627201014889750000000000000000000000 : ℝ)=1 ∨ (1+(2254923662016414154606900507279770057674287832663477051276985559444144894804474706753/26311219542043312804268857537787333468768956143627201014889750000000000000000000000 : ℝ)^2)*(110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ) ≤ 2*(2254923662016414154606900507279770057674287832663477051276985559444144894804474706753/26311219542043312804268857537787333468768956143627201014889750000000000000000000000 : ℝ)*(8222417/238986750 : ℝ))

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ)*(1495813058493459421/125000000000000 : ℝ)^2*((1 : ℝ)+(0 : ℝ)*(2254923662016414154606900507279770057674287832663477051276985559444144894804474706753/26311219542043312804268857537787333468768956143627201014889750000000000000000000000 : ℝ)) ≤ 8*3.14159265358979323846^2*(175907188/10354375 : ℝ)*(2254923662016414154606900507279770057674287832663477051276985559444144894804474706753/26311219542043312804268857537787333468768956143627201014889750000000000000000000000 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  ∀ (f : ℝ → ℝ) (d M : ℝ) (b0 : ℕ), HierarchyLaw.Envelope f d M →
    (b0 ∉ ([9, 80, 97] : List ℕ) → HierarchyLaw.Contrast f (57697/1250 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ)) →
    (b0 ∉ ([9, 80, 97] : List ℕ) → HierarchyLaw.Contrast f (-20051/500 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ)) →
    (b0 ∉ ([33, 80, 97] : List ℕ) → HierarchyLaw.Contrast f (18901/500 : ℝ) (0 : ℝ) (2789/10 : ℝ) (1399/5 : ℝ)) →
    (b0 ∉ ([33, 80, 97] : List ℕ) → HierarchyLaw.Contrast f (-20051/500 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ)) →
    (b0 ∉ ([9, 77, 97] : List ℕ) → HierarchyLaw.Contrast f (100169/2500 : ℝ) (0 : ℝ) (555/2 : ℝ) (2787/10 : ℝ)) →
    (b0 ∉ ([9, 77, 97] : List ℕ) → HierarchyLaw.Contrast f (-5774/125 : ℝ) (0 : ℝ) (-44293/20 : ℝ) (-44127/20 : ℝ)) →
    (b0 ∉ ([9, 80, 96] : List ℕ) → HierarchyLaw.Contrast f (57697/1250 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ)) →
    (b0 ∉ ([9, 80, 96] : List ℕ) → HierarchyLaw.Contrast f (-18821/500 : ℝ) (0 : ℝ) (-40189/20 : ℝ) (-39883/20 : ℝ)) →
    (b0 ∉ ([9, 97] : List ℕ) → HierarchyLaw.Contrast f (153299/2500 : ℝ) (0 : ℝ) (49683/20 : ℝ) (49861/20 : ℝ)) →
    (b0 ∉ ([33, 97] : List ℕ) → HierarchyLaw.Contrast f (13241/250 : ℝ) (0 : ℝ) (48267/20 : ℝ) (48439/20 : ℝ)) →
    (b0 ∉ ([9, 95] : List ℕ) → HierarchyLaw.Contrast f (141149/2500 : ℝ) (0 : ℝ) (42643/20 : ℝ) (43041/20 : ℝ)) →
    (231515329/16093000 : ℝ) ≤ M

private theorem check9 : claim9 := by
  unfold claim9
  intro f d M b0 env c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  rcases le_total 0 d with hd|hd
  · have free : (b0 ∉ ([9, 80, 97] : List ℕ)) ∨ (b0 ∉ ([33, 80, 97] : List ℕ)) ∨ (b0 ∉ ([9, 77, 97] : List ℕ)) ∨ (b0 ∉ ([9, 80, 96] : List ℕ)) := by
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
      (b0 ∉ ([9, 11, 22] : List ℕ) →
        BudgetLaw.Window f (60827/2500 : ℝ) (7741/2500 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (537/10 : ℝ) (541/10 : ℝ)) →
      (b0 ∉ ([8, 11, 33] : List ℕ) →
        BudgetLaw.Window f (33087/5000 : ℝ) (19969/1250 : ℝ) (0 : ℝ) (4/5 : ℝ) (236/5 : ℝ) (237/5 : ℝ) (359/5 : ℝ) (362/5 : ℝ)) →
      (b0 ∉ ([9, 14, 33] : List ℕ) →
        BudgetLaw.Window f (43997/5000 : ℝ) (2219/5000 : ℝ) (0 : ℝ) (9/10 : ℝ) (95/2 : ℝ) (477/10 : ℝ) (711/10 : ℝ) (717/10 : ℝ)) →
      (3872581/684018000 : ℝ) ≤ W

private theorem check10 : claim10 := by
  unfold claim10
  intro f W b0 s c0 c1 c2
  have free : (b0 ∉ ([9, 11, 22] : List ℕ)) ∨
      (b0 ∉ ([8, 11, 33] : List ℕ)) ∨
      (b0 ∉ ([9, 14, 33] : List ℕ)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    omega
  rcases free with h|h|h
  · exact BudgetLaw.across s (c0 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c1 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c2 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])

def claim11 : Prop :=
  0 ≤ (231515329/16093000 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  ∀ (ι : Type) [Fintype ι] (x v : ℝ → ι → ℝ) (s : ι → ℝ) (H : ι → ι → ℝ) (a c r m d : ℝ) (b0 : ℕ),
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
    (b0 ∉ ([9, 80, 97] : List ℕ) → HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (57697/1250 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ)) →
    (b0 ∉ ([9, 80, 97] : List ℕ) → HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (-20051/500 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ)) →
    (b0 ∉ ([33, 80, 97] : List ℕ) → HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (18901/500 : ℝ) (0 : ℝ) (2789/10 : ℝ) (1399/5 : ℝ)) →
    (b0 ∉ ([33, 80, 97] : List ℕ) → HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (-20051/500 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ)) →
    (b0 ∉ ([9, 77, 97] : List ℕ) → HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (100169/2500 : ℝ) (0 : ℝ) (555/2 : ℝ) (2787/10 : ℝ)) →
    (b0 ∉ ([9, 77, 97] : List ℕ) → HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (-5774/125 : ℝ) (0 : ℝ) (-44293/20 : ℝ) (-44127/20 : ℝ)) →
    (b0 ∉ ([9, 80, 96] : List ℕ) → HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (57697/1250 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ)) →
    (b0 ∉ ([9, 80, 96] : List ℕ) → HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (-18821/500 : ℝ) (0 : ℝ) (-40189/20 : ℝ) (-39883/20 : ℝ)) →
    (b0 ∉ ([9, 97] : List ℕ) → HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (153299/2500 : ℝ) (0 : ℝ) (49683/20 : ℝ) (49861/20 : ℝ)) →
    (b0 ∉ ([33, 97] : List ℕ) → HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (13241/250 : ℝ) (0 : ℝ) (48267/20 : ℝ) (48439/20 : ℝ)) →
    (b0 ∉ ([9, 95] : List ℕ) → HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (141149/2500 : ℝ) (0 : ℝ) (42643/20 : ℝ) (43041/20 : ℝ)) →
    (b0 ∉ ([9, 11, 22] : List ℕ) →
        BudgetLaw.Window (BudgetLaw.reading H x m d) (60827/2500 : ℝ) (7741/2500 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (537/10 : ℝ) (541/10 : ℝ)) →
    (b0 ∉ ([8, 11, 33] : List ℕ) →
        BudgetLaw.Window (BudgetLaw.reading H x m d) (33087/5000 : ℝ) (19969/1250 : ℝ) (0 : ℝ) (4/5 : ℝ) (236/5 : ℝ) (237/5 : ℝ) (359/5 : ℝ) (362/5 : ℝ)) →
    (b0 ∉ ([9, 14, 33] : List ℕ) →
        BudgetLaw.Window (BudgetLaw.reading H x m d) (43997/5000 : ℝ) (2219/5000 : ℝ) (0 : ℝ) (9/10 : ℝ) (95/2 : ℝ) (477/10 : ℝ) (711/10 : ℝ) (717/10 : ℝ)) →
    False

private theorem check12 : claim12 := by
  unfold claim12
  intro ι instI x v s H a c r m d b0 hx hv ha hc hr hb ht hs hn hw hf p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 q0 q1 q2
  have am : ∀ y, HierarchyLaw.Envelope (BudgetLaw.reading H x m d) d y → (231515329/16093000 : ℝ) ≤ y :=
    fun y env => check9 _ d y b0 env p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  have bend : ∀ y, BudgetLaw.Smooth (BudgetLaw.reading H x m d) y → (3872581/684018000 : ℝ) ≤ y :=
    fun y smooth => check10 _ y b0 smooth q0 q1 q2
  exact HierarchyLaw.turn (k := (946864251128139856345474184729622524824602372772404621326280410382226469410140282511/37653442646316966814583602219123479156564964048114782061773000000000000000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) m d hx hv
    ha hc hr hb (by norm_num) ht hs hn hw hf am bend

def claim13 : Prop :=
  1 ≤ (946864251128139856345474184729622524824602372772404621326280410382226469410140282511/37653442646316966814583602219123479156564964048114782061773000000000000000000000000 : ℝ) ∧ ((946864251128139856345474184729622524824602372772404621326280410382226469410140282511/37653442646316966814583602219123479156564964048114782061773000000000000000000000000 : ℝ)=1 ∨ (1+(946864251128139856345474184729622524824602372772404621326280410382226469410140282511/37653442646316966814583602219123479156564964048114782061773000000000000000000000000 : ℝ)^2)*(110094888281644538051874664757721227092167060071854197/244891351628117599487304687500000000000000000000000000000 : ℝ) ≤ 2*(946864251128139856345474184729622524824602372772404621326280410382226469410140282511/37653442646316966814583602219123479156564964048114782061773000000000000000000000000 : ℝ)*(3872581/684018000 : ℝ))

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  (110094888281644538051874664757721227092167060071854197/244891351628117599487304687500000000000000000000000000000 : ℝ)*(1992741231134565191/250000000000000 : ℝ)^2*((1 : ℝ)+(0 : ℝ)*(946864251128139856345474184729622524824602372772404621326280410382226469410140282511/37653442646316966814583602219123479156564964048114782061773000000000000000000000000 : ℝ)) ≤ 8*3.14159265358979323846^2*(231515329/16093000 : ℝ)*(946864251128139856345474184729622524824602372772404621326280410382226469410140282511/37653442646316966814583602219123479156564964048114782061773000000000000000000000000 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  1 ≤ (5283993300119785710873620127833604301628153710496229212242300892326827835898737763/376534426463169668145836022191234791565649640481147820617730000000000000000000000 : ℝ) ∧ ((5283993300119785710873620127833604301628153710496229212242300892326827835898737763/376534426463169668145836022191234791565649640481147820617730000000000000000000000 : ℝ)=1 ∨ (1+(5283993300119785710873620127833604301628153710496229212242300892326827835898737763/376534426463169668145836022191234791565649640481147820617730000000000000000000000 : ℝ)^2)*(110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ) ≤ 2*(5283993300119785710873620127833604301628153710496229212242300892326827835898737763/376534426463169668145836022191234791565649640481147820617730000000000000000000000 : ℝ)*(3872581/684018000 : ℝ))

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  (110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ)*(2227984601902831211/500000000000000 : ℝ)^2*((1 : ℝ)+(0 : ℝ)*(5283993300119785710873620127833604301628153710496229212242300892326827835898737763/376534426463169668145836022191234791565649640481147820617730000000000000000000000 : ℝ)) ≤ 8*3.14159265358979323846^2*(231515329/16093000 : ℝ)*(5283993300119785710873620127833604301628153710496229212242300892326827835898737763/376534426463169668145836022191234791565649640481147820617730000000000000000000000 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  ∀ (f : ℝ → ℝ) (d M : ℝ) (b0 b1 : ℕ), HierarchyLaw.Envelope f d M →
    (b0 ∉ ([9, 80, 97] : List ℕ) ∧ b1 ∉ ([9, 80, 97] : List ℕ) → HierarchyLaw.Contrast f (57697/1250 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ)) →
    (b0 ∉ ([9, 80, 97] : List ℕ) ∧ b1 ∉ ([9, 80, 97] : List ℕ) → HierarchyLaw.Contrast f (-20051/500 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ)) →
    (b0 ∉ ([33, 80, 97] : List ℕ) ∧ b1 ∉ ([33, 80, 97] : List ℕ) → HierarchyLaw.Contrast f (18901/500 : ℝ) (0 : ℝ) (2789/10 : ℝ) (1399/5 : ℝ)) →
    (b0 ∉ ([33, 80, 97] : List ℕ) ∧ b1 ∉ ([33, 80, 97] : List ℕ) → HierarchyLaw.Contrast f (-20051/500 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ)) →
    (b0 ∉ ([35, 80, 97] : List ℕ) ∧ b1 ∉ ([35, 80, 97] : List ℕ) → HierarchyLaw.Contrast f (168389/5000 : ℝ) (0 : ℝ) (2257/10 : ℝ) (453/2 : ℝ)) →
    (b0 ∉ ([35, 80, 97] : List ℕ) ∧ b1 ∉ ([35, 80, 97] : List ℕ) → HierarchyLaw.Contrast f (-20051/500 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ)) →
    (b0 ∉ ([33, 77, 97] : List ℕ) ∧ b1 ∉ ([33, 77, 97] : List ℕ) → HierarchyLaw.Contrast f (3964/125 : ℝ) (0 : ℝ) (2067/10 : ℝ) (1038/5 : ℝ)) →
    (b0 ∉ ([33, 77, 97] : List ℕ) ∧ b1 ∉ ([33, 77, 97] : List ℕ) → HierarchyLaw.Contrast f (-5774/125 : ℝ) (0 : ℝ) (-44293/20 : ℝ) (-44127/20 : ℝ)) →
    (b0 ∉ ([33, 80, 96] : List ℕ) ∧ b1 ∉ ([33, 80, 96] : List ℕ) → HierarchyLaw.Contrast f (18901/500 : ℝ) (0 : ℝ) (2789/10 : ℝ) (1399/5 : ℝ)) →
    (b0 ∉ ([33, 80, 96] : List ℕ) ∧ b1 ∉ ([33, 80, 96] : List ℕ) → HierarchyLaw.Contrast f (-18821/500 : ℝ) (0 : ℝ) (-40189/20 : ℝ) (-39883/20 : ℝ)) →
    (b0 ∉ ([9, 77, 97] : List ℕ) ∧ b1 ∉ ([9, 77, 97] : List ℕ) → HierarchyLaw.Contrast f (100169/2500 : ℝ) (0 : ℝ) (555/2 : ℝ) (2787/10 : ℝ)) →
    (b0 ∉ ([9, 77, 97] : List ℕ) ∧ b1 ∉ ([9, 77, 97] : List ℕ) → HierarchyLaw.Contrast f (-5774/125 : ℝ) (0 : ℝ) (-44293/20 : ℝ) (-44127/20 : ℝ)) →
    (b0 ∉ ([9, 78, 97] : List ℕ) ∧ b1 ∉ ([9, 78, 97] : List ℕ) → HierarchyLaw.Contrast f (4993/125 : ℝ) (0 : ℝ) (2777/10 : ℝ) (2791/10 : ℝ)) →
    (b0 ∉ ([9, 78, 97] : List ℕ) ∧ b1 ∉ ([9, 78, 97] : List ℕ) → HierarchyLaw.Contrast f (-115789/2500 : ℝ) (0 : ℝ) (-44289/20 : ℝ) (-44119/20 : ℝ)) →
    (b0 ∉ ([9, 77, 96] : List ℕ) ∧ b1 ∉ ([9, 77, 96] : List ℕ) → HierarchyLaw.Contrast f (100169/2500 : ℝ) (0 : ℝ) (555/2 : ℝ) (2787/10 : ℝ)) →
    (b0 ∉ ([9, 77, 96] : List ℕ) ∧ b1 ∉ ([9, 77, 96] : List ℕ) → HierarchyLaw.Contrast f (-10933/250 : ℝ) (0 : ℝ) (-41633/20 : ℝ) (-41327/20 : ℝ)) →
    (b0 ∉ ([9, 80, 96] : List ℕ) ∧ b1 ∉ ([9, 80, 96] : List ℕ) → HierarchyLaw.Contrast f (57697/1250 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ)) →
    (b0 ∉ ([9, 80, 96] : List ℕ) ∧ b1 ∉ ([9, 80, 96] : List ℕ) → HierarchyLaw.Contrast f (-18821/500 : ℝ) (0 : ℝ) (-40189/20 : ℝ) (-39883/20 : ℝ)) →
    (b0 ∉ ([9, 80, 95] : List ℕ) ∧ b1 ∉ ([9, 80, 95] : List ℕ) → HierarchyLaw.Contrast f (57697/1250 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ)) →
    (b0 ∉ ([9, 80, 95] : List ℕ) ∧ b1 ∉ ([9, 80, 95] : List ℕ) → HierarchyLaw.Contrast f (-19781/500 : ℝ) (0 : ℝ) (-36029/20 : ℝ) (-35643/20 : ℝ)) →
    (b0 ∉ ([9, 97] : List ℕ) ∧ b1 ∉ ([9, 97] : List ℕ) → HierarchyLaw.Contrast f (153299/2500 : ℝ) (0 : ℝ) (49683/20 : ℝ) (49861/20 : ℝ)) →
    (b0 ∉ ([33, 97] : List ℕ) ∧ b1 ∉ ([33, 97] : List ℕ) → HierarchyLaw.Contrast f (13241/250 : ℝ) (0 : ℝ) (48267/20 : ℝ) (48439/20 : ℝ)) →
    (b0 ∉ ([35, 97] : List ℕ) ∧ b1 ∉ ([35, 97] : List ℕ) → HierarchyLaw.Contrast f (244199/5000 : ℝ) (0 : ℝ) (47203/20 : ℝ) (47373/20 : ℝ)) →
    (b0 ∉ ([33, 95] : List ℕ) ∧ b1 ∉ ([33, 95] : List ℕ) → HierarchyLaw.Contrast f (6013/125 : ℝ) (0 : ℝ) (41227/20 : ℝ) (41619/20 : ℝ)) →
    (b0 ∉ ([9, 95] : List ℕ) ∧ b1 ∉ ([9, 95] : List ℕ) → HierarchyLaw.Contrast f (141149/2500 : ℝ) (0 : ℝ) (42643/20 : ℝ) (43041/20 : ℝ)) →
    (b0 ∉ ([9, 96] : List ℕ) ∧ b1 ∉ ([9, 96] : List ℕ) → HierarchyLaw.Contrast f (130949/2500 : ℝ) (0 : ℝ) (46883/20 : ℝ) (47201/20 : ℝ)) →
    (5031526/402325 : ℝ) ≤ M

private theorem check17 : claim17 := by
  unfold claim17
  intro f d M b0 b1 env c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25
  rcases le_total 0 d with hd|hd
  · have free : (b0 ∉ ([9, 80, 97] : List ℕ) ∧ b1 ∉ ([9, 80, 97] : List ℕ)) ∨ (b0 ∉ ([33, 80, 97] : List ℕ) ∧ b1 ∉ ([33, 80, 97] : List ℕ)) ∨ (b0 ∉ ([35, 80, 97] : List ℕ) ∧ b1 ∉ ([35, 80, 97] : List ℕ)) ∨ (b0 ∉ ([33, 77, 97] : List ℕ) ∧ b1 ∉ ([33, 77, 97] : List ℕ)) ∨ (b0 ∉ ([33, 80, 96] : List ℕ) ∧ b1 ∉ ([33, 80, 96] : List ℕ)) ∨ (b0 ∉ ([9, 77, 97] : List ℕ) ∧ b1 ∉ ([9, 77, 97] : List ℕ)) ∨ (b0 ∉ ([9, 78, 97] : List ℕ) ∧ b1 ∉ ([9, 78, 97] : List ℕ)) ∨ (b0 ∉ ([9, 77, 96] : List ℕ) ∧ b1 ∉ ([9, 77, 96] : List ℕ)) ∨ (b0 ∉ ([9, 80, 96] : List ℕ) ∧ b1 ∉ ([9, 80, 96] : List ℕ)) ∨ (b0 ∉ ([9, 80, 95] : List ℕ) ∧ b1 ∉ ([9, 80, 95] : List ℕ)) := by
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

def claim18 : Prop :=
  ∀ (f : ℝ → ℝ) (W : ℝ) (b0 b1 : ℕ), BudgetLaw.Smooth f W →
      (b0 ∉ ([8, 11, 22] : List ℕ) ∧ b1 ∉ ([8, 11, 22] : List ℕ) →
        BudgetLaw.Window f (33087/5000 : ℝ) (7741/2500 : ℝ) (0 : ℝ) (4/5 : ℝ) (236/5 : ℝ) (237/5 : ℝ) (272/5 : ℝ) (274/5 : ℝ)) →
      (b0 ∉ ([9, 13, 33] : List ℕ) ∧ b1 ∉ ([9, 13, 33] : List ℕ) →
        BudgetLaw.Window f (20619/2500 : ℝ) (-27/250 : ℝ) (0 : ℝ) (9/10 : ℝ) (473/10 : ℝ) (95/2 : ℝ) (711/10 : ℝ) (717/10 : ℝ)) →
      (b0 ∉ ([9, 14, 35] : List ℕ) ∧ b1 ∉ ([9, 14, 35] : List ℕ) →
        BudgetLaw.Window f (43997/5000 : ℝ) (-9201/2500 : ℝ) (0 : ℝ) (9/10 : ℝ) (95/2 : ℝ) (477/10 : ℝ) (622/5 : ℝ) (1249/10 : ℝ)) →
      (b0 ∉ ([14, 33, 77] : List ℕ) ∧ b1 ∉ ([14, 33, 77] : List ℕ) →
        BudgetLaw.Window (fun t => -f t) (2219/5000 : ℝ) (3964/125 : ℝ) (0 : ℝ) (1/5 : ℝ) (118/5 : ℝ) (121/5 : ℝ) (2309/10 : ℝ) (1156/5 : ℝ)) →
      (859297/579086640 : ℝ) ≤ W

private theorem check18 : claim18 := by
  unfold claim18
  intro f W b0 b1 s c0 c1 c2 c3
  have free : (b0 ∉ ([8, 11, 22] : List ℕ) ∧ b1 ∉ ([8, 11, 22] : List ℕ)) ∨
      (b0 ∉ ([9, 13, 33] : List ℕ) ∧ b1 ∉ ([9, 13, 33] : List ℕ)) ∨
      (b0 ∉ ([9, 14, 35] : List ℕ) ∧ b1 ∉ ([9, 14, 35] : List ℕ)) ∨
      (b0 ∉ ([14, 33, 77] : List ℕ) ∧ b1 ∉ ([14, 33, 77] : List ℕ)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    omega
  rcases free with h|h|h|h
  · exact BudgetLaw.across s (c0 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c1 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across s (c2 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])
  · exact BudgetLaw.across (BudgetLaw.reverse s) (c3 h) (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])

def claim19 : Prop :=
  0 ≤ (5031526/402325 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  1 ≤ (128430835930212529343407102700802443053883489119968473602969798240555468694095030561/19923274667560284129628826661148499829212497854902564222071275000000000000000000000 : ℝ) ∧ ((128430835930212529343407102700802443053883489119968473602969798240555468694095030561/19923274667560284129628826661148499829212497854902564222071275000000000000000000000 : ℝ)=1 ∨ (1+(128430835930212529343407102700802443053883489119968473602969798240555468694095030561/19923274667560284129628826661148499829212497854902564222071275000000000000000000000 : ℝ)^2)*(110094888281644538051874664757721227092167060071854197/244891351628117599487304687500000000000000000000000000000 : ℝ) ≤ 2*(128430835930212529343407102700802443053883489119968473602969798240555468694095030561/19923274667560284129628826661148499829212497854902564222071275000000000000000000000 : ℝ)*(859297/579086640 : ℝ))

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  (110094888281644538051874664757721227092167060071854197/244891351628117599487304687500000000000000000000000000000 : ℝ)*(3762821847018775511/1000000000000000 : ℝ)^2*((1 : ℝ)+(0 : ℝ)*(128430835930212529343407102700802443053883489119968473602969798240555468694095030561/19923274667560284129628826661148499829212497854902564222071275000000000000000000000 : ℝ)) ≤ 8*3.14159265358979323846^2*(5031526/402325 : ℝ)*(128430835930212529343407102700802443053883489119968473602969798240555468694095030561/19923274667560284129628826661148499829212497854902564222071275000000000000000000000 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  1 ≤ (135594560622164990935247039217058561688010416411736305062603403857467974657584659529/39846549335120568259257653322296999658424995709805128444142550000000000000000000000 : ℝ) ∧ ((135594560622164990935247039217058561688010416411736305062603403857467974657584659529/39846549335120568259257653322296999658424995709805128444142550000000000000000000000 : ℝ)=1 ∨ (1+(135594560622164990935247039217058561688010416411736305062603403857467974657584659529/39846549335120568259257653322296999658424995709805128444142550000000000000000000000 : ℝ)^2)*(110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ) ≤ 2*(135594560622164990935247039217058561688010416411736305062603403857467974657584659529/39846549335120568259257653322296999658424995709805128444142550000000000000000000000 : ℝ)*(859297/579086640 : ℝ))

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  (110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ)*(2045875266431439327/1000000000000000 : ℝ)^2*((1 : ℝ)+(0 : ℝ)*(135594560622164990935247039217058561688010416411736305062603403857467974657584659529/39846549335120568259257653322296999658424995709805128444142550000000000000000000000 : ℝ)) ≤ 8*3.14159265358979323846^2*(5031526/402325 : ℝ)*(135594560622164990935247039217058561688010416411736305062603403857467974657584659529/39846549335120568259257653322296999658424995709805128444142550000000000000000000000 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  ∀ (f : ℝ → ℝ) (d J : ℝ), 0 ≤ J → HierarchyLaw.Envelope f d (1708561333244115667551304225083795311259654116062099681041614637083503486182102430424578964829558086124004459677401088000000000000000000000000/1275755716317637823231874092069162947400214829110377203994119727402702379834571856445837302268320232916096035276338638887868054890519291593569 : ℝ) →
    HierarchyLaw.Contrast f (60827/2500 : ℝ) (0 : ℝ) (228/5 : ℝ) (467/10 : ℝ) →
    HierarchyLaw.Contrast f (11851/1000 : ℝ) (0 : ℝ) (-392/5 : ℝ) (-777/10 : ℝ) →
    HierarchyLaw.Contrast f (57697/1250 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ) →
    False

private theorem check24 : claim24 := by
  unfold claim24
  intro f d J hj env c0 c1 c2
  rcases le_total 0 d with hd|hd
  · linarith only [hj, hd, (HierarchyLaw.pair env c0).1 hd, (HierarchyLaw.pair env c1).1 hd]
  · linarith only [hj, hd, (HierarchyLaw.pair env c2).2 hd]

def claim25 : Prop :=
  ∀ (f : ℝ → ℝ) (d J : ℝ), 0 ≤ J → HierarchyLaw.Envelope f d (5339254166387861461097825703386860347686419112694061503255045740885948394319070095076809265092369019137513936491878400000000000000000000000000/1250123768569089733783774894836063099038160826069875410969597506669983207413655094700593453864615032516836223938748572326967386326520834630817 : ℝ) →
    HierarchyLaw.Contrast f (60827/2500 : ℝ) (0 : ℝ) (228/5 : ℝ) (467/10 : ℝ) →
    HierarchyLaw.Contrast f (11851/1000 : ℝ) (0 : ℝ) (-392/5 : ℝ) (-777/10 : ℝ) →
    HierarchyLaw.Contrast f (57697/1250 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ) →
    False

private theorem check25 : claim25 := by
  unfold claim25
  intro f d J hj env c0 c1 c2
  rcases le_total 0 d with hd|hd
  · linarith only [hj, hd, (HierarchyLaw.pair env c0).1 hd, (HierarchyLaw.pair env c1).1 hd]
  · linarith only [hj, hd, (HierarchyLaw.pair env c2).2 hd]

theorem constraints : ((((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ ((claim9 ∧ claim10) ∧ (claim11 ∧ claim12)))) ∧ (((claim13 ∧ (claim14 ∧ claim15)) ∧ (claim16 ∧ (claim17 ∧ claim18))) ∧ ((claim19 ∧ (claim20 ∧ claim21)) ∧ ((claim22 ∧ claim23) ∧ (claim24 ∧ claim25))))) :=
  ⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨⟨check9, check10⟩, ⟨check11, check12⟩⟩⟩⟩, ⟨⟨⟨check13, ⟨check14, check15⟩⟩, ⟨check16, ⟨check17, check18⟩⟩⟩, ⟨⟨check19, ⟨check20, check21⟩⟩, ⟨⟨check22, check23⟩, ⟨check24, check25⟩⟩⟩⟩⟩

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
