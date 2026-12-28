-- Composed exclusions and calibration lower bounds after application of measurement gates.
-- Instrument and model compilation, existence of calibration witnesses and input data are external.
import PhysicsCAS.Hierarchy

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ (f : ℝ → ℝ) (d M : ℝ), HierarchyLaw.Envelope f d M →
    HierarchyLaw.Contrast f (886275239/25000000 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ) →
    HierarchyLaw.Contrast f (-116661481/2500000 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ) →
    HierarchyLaw.Contrast f (1357809449/25000000 : ℝ) (0 : ℝ) (49683/20 : ℝ) (49861/20 : ℝ) →
    (9880527763219/828350000000 : ℝ) ≤ M

private theorem check0 : claim0 := by
  unfold claim0
  intro f d M  env c0 c1 c2
  rcases le_total 0 d with hd|hd
  · linarith only [hd, (HierarchyLaw.pair env c0).1 hd, (HierarchyLaw.pair env c1).1 hd]
  · linarith only [hd, (HierarchyLaw.pair env c2).2 hd]

def claim1 : Prop :=
  ∀ (f : ℝ → ℝ) (W : ℝ), BudgetLaw.Smooth f W →
      BudgetLaw.Window f (314898467/25000000 : ℝ) (107865413/25000000 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (711/10 : ℝ) (717/10 : ℝ) →
      (43170610243/3500752500000 : ℝ) ≤ W

private theorem check1 : claim1 := by
  unfold claim1
  intro f W s c0
  exact BudgetLaw.across s c0 (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])

def claim2 : Prop :=
  0 ≤ (9880527763219/828350000000 : ℝ)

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
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (886275239/25000000 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ) →
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (-116661481/2500000 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ) →
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (1357809449/25000000 : ℝ) (0 : ℝ) (49683/20 : ℝ) (49861/20 : ℝ) →
    BudgetLaw.Window (BudgetLaw.reading H x m d) (314898467/25000000 : ℝ) (107865413/25000000 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (711/10 : ℝ) (717/10 : ℝ) →
    False

private theorem check3 : claim3 := by
  unfold claim3
  intro ι instI x v s H a c r m d  hx hv ha hc hr hb ht hs hn hw hf p0 p1 p2 q0
  have am : ∀ y, HierarchyLaw.Envelope (BudgetLaw.reading H x m d) d y → (9880527763219/828350000000 : ℝ) ≤ y :=
    fun y env => check0 _ d y  env p0 p1 p2
  have bend : ∀ y, BudgetLaw.Smooth (BudgetLaw.reading H x m d) y → (43170610243/3500752500000 : ℝ) ≤ y :=
    fun y smooth => check1 _ y  smooth q0
  exact HierarchyLaw.turn (k := (301959864860869556972294107027752787517138444405720290756577931956787290765082343667/5505927934131254581377790890532206857799593799488482282617750000000000000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) m d hx hv
    ha hc hr hb (by norm_num) ht hs hn hw hf am bend

def claim4 : Prop :=
  1 ≤ (301959864860869556972294107027752787517138444405720290756577931956787290765082343667/5505927934131254581377790890532206857799593799488482282617750000000000000000000000 : ℝ) ∧ ((301959864860869556972294107027752787517138444405720290756577931956787290765082343667/5505927934131254581377790890532206857799593799488482282617750000000000000000000000 : ℝ)=1 ∨ (1+(301959864860869556972294107027752787517138444405720290756577931956787290765082343667/5505927934131254581377790890532206857799593799488482282617750000000000000000000000 : ℝ)^2)*(110094888281644538051874664757721227092167060071854197/244891351628117599487304687500000000000000000000000000000 : ℝ) ≤ 2*(301959864860869556972294107027752787517138444405720290756577931956787290765082343667/5505927934131254581377790890532206857799593799488482282617750000000000000000000000 : ℝ)*(43170610243/3500752500000 : ℝ))

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  (110094888281644538051874664757721227092167060071854197/244891351628117599487304687500000000000000000000000000000 : ℝ)*(5359330006575916101/500000000000000 : ℝ)^2*((1 : ℝ)+(0 : ℝ)*(301959864860869556972294107027752787517138444405720290756577931956787290765082343667/5505927934131254581377790890532206857799593799488482282617750000000000000000000000 : ℝ)) ≤ 8*3.14159265358979323846^2*(9880527763219/828350000000 : ℝ)*(301959864860869556972294107027752787517138444405720290756577931956787290765082343667/5505927934131254581377790890532206857799593799488482282617750000000000000000000000 : ℝ)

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
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (886275239/25000000 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ) →
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (-116661481/2500000 : ℝ) (0 : ℝ) (-42849/20 : ℝ) (-42683/20 : ℝ) →
    HierarchyLaw.Contrast (BudgetLaw.reading H x m d) (1357809449/25000000 : ℝ) (0 : ℝ) (49683/20 : ℝ) (49861/20 : ℝ) →
    BudgetLaw.Window (BudgetLaw.reading H x m d) (314898467/25000000 : ℝ) (107865413/25000000 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (711/10 : ℝ) (717/10 : ℝ) →
    False

private theorem check6 : claim6 := by
  unfold claim6
  intro ι instI x v s H a c r m d  hx hv ha hc hr hb ht hs hn hw hf p0 p1 p2 q0
  have am : ∀ y, HierarchyLaw.Envelope (BudgetLaw.reading H x m d) d y → (9880527763219/828350000000 : ℝ) ≤ y :=
    fun y env => check0 _ d y  env p0 p1 p2
  have bend : ∀ y, BudgetLaw.Smooth (BudgetLaw.reading H x m d) y → (43170610243/3500752500000 : ℝ) ≤ y :=
    fun y smooth => check1 _ y  smooth q0
  exact HierarchyLaw.turn (k := (675897352453861275130607722667535191255450306808902233636365018245308147579944137311/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) m d hx hv
    ha hc hr hb (by norm_num) ht hs hn hw hf am bend

def claim7 : Prop :=
  1 ≤ (675897352453861275130607722667535191255450306808902233636365018245308147579944137311/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ) ∧ ((675897352453861275130607722667535191255450306808902233636365018245308147579944137311/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)=1 ∨ (1+(675897352453861275130607722667535191255450306808902233636365018245308147579944137311/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)^2)*(110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ) ≤ 2*(675897352453861275130607722667535191255450306808902233636365018245308147579944137311/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)*(43170610243/3500752500000 : ℝ))

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ)*(6000262840507152717/1000000000000000 : ℝ)^2*((1 : ℝ)+(0 : ℝ)*(675897352453861275130607722667535191255450306808902233636365018245308147579944137311/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)) ≤ 8*3.14159265358979323846^2*(9880527763219/828350000000 : ℝ)*(675897352453861275130607722667535191255450306808902233636365018245308147579944137311/22023711736525018325511163562128827431198375197953929130471000000000000000000000000 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  ∀ (f : ℝ → ℝ) (d J : ℝ), 0 ≤ J → HierarchyLaw.Envelope f d (89384070138342562528039093981789174883731783336160531518642695893730323931746821866019781918191931200815584997715968000000000000000000000000/23915108244185460490618097080539773394988056055665540938675960044345098605417679060217928737502803601502248919982712127571241443104262575509 : ℝ) →
    HierarchyLaw.Contrast f (314898467/25000000 : ℝ) (0 : ℝ) (228/5 : ℝ) (467/10 : ℝ) →
    HierarchyLaw.Contrast f (173117/500000 : ℝ) (0 : ℝ) (-392/5 : ℝ) (-777/10 : ℝ) →
    HierarchyLaw.Contrast f (886275239/25000000 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ) →
    False

private theorem check9 : claim9 := by
  unfold claim9
  intro f d J hj env c0 c1 c2
  rcases le_total 0 d with hd|hd
  · linarith only [hj, hd, (HierarchyLaw.pair env c0).1 hd, (HierarchyLaw.pair env c1).1 hd]
  · linarith only [hj, hd, (HierarchyLaw.pair env c2).2 hd]

def claim10 : Prop :=
  ∀ (f : ℝ → ℝ) (d J : ℝ), 0 ≤ J → HierarchyLaw.Envelope f d (4469203506917128126401954699089458744186589166808026575932134794686516196587341093300989095909596560040779249885798400000000000000000000000000/374715720823963177700445587443918250325625026512851778309255929488678376187163830640075299573275639021267980456041968926867116681871931393279 : ℝ) →
    HierarchyLaw.Contrast f (886275239/25000000 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ) →
    HierarchyLaw.Contrast f (-116661481/2500000 : ℝ) J (-42849/20 : ℝ) (-42683/20 : ℝ) →
    HierarchyLaw.Contrast f (886275239/25000000 : ℝ) (0 : ℝ) (3497/10 : ℝ) (3509/10 : ℝ) →
    (973073882955216943031655408368732243936475851178415564365280369225341629780647853425857473262552893916904984861974464901162545939866485163152240015303/65743873218564339527543178317035457019630910901679844504358952828788621102037894085801211310131210866281467171012563448218835621834430362950800550000000 : ℝ) ≤ J

private theorem check10 : claim10 := by
  unfold claim10
  intro f d J hj env c0 c1 c2
  rcases le_total 0 d with hd|hd
  · linarith only [hj, hd, (HierarchyLaw.pair env c0).1 hd, (HierarchyLaw.pair env c1).1 hd]
  · linarith only [hj, hd, (HierarchyLaw.pair env c2).2 hd]

theorem constraints : (((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) ∧ ((claim5 ∧ (claim6 ∧ claim7)) ∧ (claim8 ∧ (claim9 ∧ claim10)))) :=
  ⟨⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩, ⟨⟨check5, ⟨check6, check7⟩⟩, ⟨check8, ⟨check9, check10⟩⟩⟩⟩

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
