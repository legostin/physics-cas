-- Interval heights, response factors and physical inputs are external.
-- Each surviving window may have its own unknown time origin.
import PhysicsCAS.Budget

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ (f : ℝ → ℝ) (W : ℝ), BudgetLaw.Smooth f W →
      BudgetLaw.Window f (60827/2500 : ℝ) (7741/2500 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (537/10 : ℝ) (541/10 : ℝ) →
      (8222417/238986750 : ℝ) ≤ W

private theorem check0 : claim0 := by
  unfold claim0
  intro f W s c0
  exact BudgetLaw.across s c0 (by norm_num [BudgetLaw.Box, BudgetLaw.Ends, BudgetLaw.Test])

def claim1 : Prop :=
  ∀ (f : ℝ → ℝ) (W : ℝ) (b0 : ℕ), BudgetLaw.Smooth f W →
      (b0 ∉ ([9, 11, 22] : List ℕ) →
        BudgetLaw.Window f (60827/2500 : ℝ) (7741/2500 : ℝ) (0 : ℝ) (9/10 : ℝ) (93/2 : ℝ) (467/10 : ℝ) (537/10 : ℝ) (541/10 : ℝ)) →
      (b0 ∉ ([8, 11, 33] : List ℕ) →
        BudgetLaw.Window f (33087/5000 : ℝ) (19969/1250 : ℝ) (0 : ℝ) (4/5 : ℝ) (236/5 : ℝ) (237/5 : ℝ) (359/5 : ℝ) (362/5 : ℝ)) →
      (b0 ∉ ([9, 14, 33] : List ℕ) →
        BudgetLaw.Window f (43997/5000 : ℝ) (2219/5000 : ℝ) (0 : ℝ) (9/10 : ℝ) (95/2 : ℝ) (477/10 : ℝ) (711/10 : ℝ) (717/10 : ℝ)) →
      (3872581/684018000 : ℝ) ≤ W

private theorem check1 : claim1 := by
  unfold claim1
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

def claim2 : Prop :=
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

private theorem check2 : claim2 := by
  unfold claim2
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

def claim3 : Prop :=
  (859297/579086640 : ℝ) / (8990909627454849/1000000000000000 : ℝ) = (10741212500000000000/65081445583831003238967 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  (3682602066149764955516242980957031250000000000000000000000/796930986702411365185153066445939993168499914196102568882851 : ℝ) * (12245133456291924904297977436107332853/1371391569117458557128906250000000000000 : ℝ) * (4 : ℝ) * (1 : ℝ) = (10741212500000000000/65081445583831003238967 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  BudgetLaw.factor 1 (690812988980237237855937165623155048941281361483805298251711137279206675318788879867/398465493351205682592576533222969996584249957098051284441425500000000000000000000000 : ℝ) * (4 : ℝ) * (12245133456291924904297977436107332853/342847892279364639282226562500000000000000 : ℝ) ≤ (10741212500000000000/65081445583831003238967 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num [BudgetLaw.factor]

def claim6 : Prop :=
  BudgetLaw.factor 1 (1 : ℝ) * (4 : ℝ) * (110094888281644538051874664757721227092167060071854197/342847892279364639282226562500000000000000000000000000000 : ℝ) < (859297/579086640 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num [BudgetLaw.factor]

def claim7 : Prop :=
  ∀ (ι : Type) [Fintype ι] (x v : ℝ → ι → ℝ) (s : ι → ℝ)
    (H : ι → ι → ℝ) (a b : ℝ) (y d : ℝ) (b0 b1 : ℕ),
    (∀ t i, HasDerivAt (fun z => x z i) (v t i) t) →
    (∀ t i, HasDerivAt (fun z => v z i) (-s i*x t i) t) →
    (∀ t, BudgetLaw.norm2 (v t) + BudgetLaw.stored s (x t) ≤ (12245133456291924904297977436107332853/342847892279364639282226562500000000000000 : ℝ)) →
    0 < a →
    a ≤ b →
    b ≤ (1 : ℝ) * a →
    (∀ i, a^2 ≤ s i ∧ s i ≤ b^2) →
    BudgetLaw.Bounded H (8990909627454849/250000000000000 : ℝ) →
    (b0 ∉ ([8, 11, 22] : List ℕ) ∧ b1 ∉ ([8, 11, 22] : List ℕ) →
        BudgetLaw.Window (BudgetLaw.reading H x y d) (33087/5000 : ℝ) (7741/2500 : ℝ) (0 : ℝ) (4/5 : ℝ) (236/5 : ℝ) (237/5 : ℝ) (272/5 : ℝ) (274/5 : ℝ)) →
    (b0 ∉ ([9, 13, 33] : List ℕ) ∧ b1 ∉ ([9, 13, 33] : List ℕ) →
        BudgetLaw.Window (BudgetLaw.reading H x y d) (20619/2500 : ℝ) (-27/250 : ℝ) (0 : ℝ) (9/10 : ℝ) (473/10 : ℝ) (95/2 : ℝ) (711/10 : ℝ) (717/10 : ℝ)) →
    (b0 ∉ ([9, 14, 35] : List ℕ) ∧ b1 ∉ ([9, 14, 35] : List ℕ) →
        BudgetLaw.Window (BudgetLaw.reading H x y d) (43997/5000 : ℝ) (-9201/2500 : ℝ) (0 : ℝ) (9/10 : ℝ) (95/2 : ℝ) (477/10 : ℝ) (622/5 : ℝ) (1249/10 : ℝ)) →
    (b0 ∉ ([14, 33, 77] : List ℕ) ∧ b1 ∉ ([14, 33, 77] : List ℕ) →
        BudgetLaw.Window (fun t => -(BudgetLaw.reading H x y d) t) (2219/5000 : ℝ) (3964/125 : ℝ) (0 : ℝ) (1/5 : ℝ) (118/5 : ℝ) (121/5 : ℝ) (2309/10 : ℝ) (1156/5 : ℝ)) →
    False

private theorem check7 : claim7 := by
  unfold claim7
  intro ι instI x v s H a b y d b0 b1 hx hv hw ha hb hr hs hH c0 c1 c2 c3
  have data : ∀ K, BudgetLaw.Smooth (BudgetLaw.reading H x y d) K → (859297/579086640 : ℝ) ≤ K :=
    fun K h => check2 _ K b0 b1 h c0 c1 c2 c3
  have z := BudgetLaw.harmonicFamily y d hx hv ha (ha.trans_le hb) (by norm_num) hs hH hw
  exact BudgetLaw.noSignal (U := (12245133456291924904297977436107332853/342847892279364639282226562500000000000000 : ℝ)) ha hb hr (by norm_num) (by norm_num) le_rfl z data
    (by norm_num [BudgetLaw.factor])

def claim8 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x v : ℝ → ι → ℝ) (s : ι → ℝ)
    (e : ι → ℝ) (y d : ℝ) (b0 b1 : ℕ),
    (∀ t i, HasDerivAt (fun z => x z i) (v t i) t) →
    (∀ t i, HasDerivAt (fun z => v z i) (-s i*x t i) t) →
    (∀ t, BudgetLaw.norm2 (v t) + BudgetLaw.stored s (x t) ≤ (12245133456291924904297977436107332853/342847892279364639282226562500000000000000 : ℝ)) →
    (∀ i, 0 ≤ s i) →
    (∀ i, |e i| ≤ (8990909627454849/250000000000000 : ℝ)) →
    (b0 ∉ ([8, 11, 22] : List ℕ) ∧ b1 ∉ ([8, 11, 22] : List ℕ) →
        BudgetLaw.Window (BudgetLaw.reading (BudgetLaw.diag e) x y d) (33087/5000 : ℝ) (7741/2500 : ℝ) (0 : ℝ) (4/5 : ℝ) (236/5 : ℝ) (237/5 : ℝ) (272/5 : ℝ) (274/5 : ℝ)) →
    (b0 ∉ ([9, 13, 33] : List ℕ) ∧ b1 ∉ ([9, 13, 33] : List ℕ) →
        BudgetLaw.Window (BudgetLaw.reading (BudgetLaw.diag e) x y d) (20619/2500 : ℝ) (-27/250 : ℝ) (0 : ℝ) (9/10 : ℝ) (473/10 : ℝ) (95/2 : ℝ) (711/10 : ℝ) (717/10 : ℝ)) →
    (b0 ∉ ([9, 14, 35] : List ℕ) ∧ b1 ∉ ([9, 14, 35] : List ℕ) →
        BudgetLaw.Window (BudgetLaw.reading (BudgetLaw.diag e) x y d) (43997/5000 : ℝ) (-9201/2500 : ℝ) (0 : ℝ) (9/10 : ℝ) (95/2 : ℝ) (477/10 : ℝ) (622/5 : ℝ) (1249/10 : ℝ)) →
    (b0 ∉ ([14, 33, 77] : List ℕ) ∧ b1 ∉ ([14, 33, 77] : List ℕ) →
        BudgetLaw.Window (fun t => -(BudgetLaw.reading (BudgetLaw.diag e) x y d) t) (2219/5000 : ℝ) (3964/125 : ℝ) (0 : ℝ) (1/5 : ℝ) (118/5 : ℝ) (121/5 : ℝ) (2309/10 : ℝ) (1156/5 : ℝ)) →
    False

private theorem check8 : claim8 := by
  unfold claim8
  intro ι instI instD x v s e y d b0 b1 hx hv hw hs he c0 c1 c2 c3
  have data : ∀ K, BudgetLaw.Smooth (BudgetLaw.reading (BudgetLaw.diag e) x y d) K → (859297/579086640 : ℝ) ≤ K :=
    fun K h => check2 _ K b0 b1 h c0 c1 c2 c3
  have z := BudgetLaw.independentFamily y d hx hv hs (by norm_num) he hw
  have u := data _ z
  norm_num at u

theorem constraints : (((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ (claim7 ∧ claim8)))) :=
  ⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, ⟨check7, check8⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms BudgetLaw.secant
#print axioms BudgetLaw.box
#print axioms BudgetLaw.measured
#print axioms BudgetLaw.across
#print axioms BudgetLaw.energy
#print axioms BudgetLaw.harmonicFamily
#print axioms BudgetLaw.diagonal
#print axioms BudgetLaw.sharp
#print axioms BudgetLaw.mixedNorm
#print axioms BudgetLaw.waveRate
#print axioms BudgetLaw.waveMotion
#print axioms BudgetLaw.waveEnergy
#print axioms BudgetLaw.geometry
#print axioms BudgetLaw.localScale
#print axioms BudgetLaw.densitySI
#print axioms BudgetLaw.independentFamily
#print axioms BudgetLaw.ratio_mono
#print axioms BudgetLaw.noSignal
