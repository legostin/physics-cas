-- Sample brackets and contradictions on compiled monomial bounds.
-- Library coverage, input compilation and forecast subdivision are external.
import PhysicsCAS.Implicit

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ a : ℝ, 0 ≤ a → Implicit.Agrees (408347589/20231600000 : ℝ) (20653812704031/1000000000000000 : ℝ) (5927598035/36444394976 : ℝ) (12151559477615707809/62500000000000000000 : ℝ) a → Implicit.Agrees (30343103001/4046320000 : ℝ) (1534723806687579/200000000000000 : ℝ) (258749038875/36444394976 : ℝ) (21217392387946977057/2500000000000000000 : ℝ) a → False

private theorem check0 : claim0 := by
  unfold claim0
  apply Implicit.incompatible <;> norm_num

def claim1 : Prop :=
  Implicit.Agrees (408347589/20231600000 : ℝ) (20653812704031/1000000000000000 : ℝ) (17782794105/109333286086 : ℝ) (194425131529039932303/1000000000000000000000 : ℝ) (5591/5000 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  apply Implicit.reaches <;> norm_num

def claim2 : Prop :=
  Implicit.Agrees (662262243/20231600000 : ℝ) (33496561988697/1000000000000000 : ℝ) (539260085/2954953678 : ℝ) (218148585447843006047/1000000000000000000000 : ℝ) (5591/5000 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  apply Implicit.reaches <;> norm_num

def claim3 : Prop :=
  Implicit.Agrees (1099081747/20231600000 : ℝ) (55590455681513/1000000000000000 : ℝ) (26915348035/109333286086 : ℝ) (294274344681491294101/1000000000000000000000 : ℝ) (5591/5000 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  apply Implicit.reaches <;> norm_num

def claim4 : Prop :=
  Implicit.Agrees (1782501877/20231600000 : ℝ) (90157162436783/1000000000000000 : ℝ) (37153522905/109333286086 : ℝ) (406211674887511879983/1000000000000000000000 : ℝ) (5591/5000 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  apply Implicit.reaches <;> norm_num

def claim5 : Prop :=
  Implicit.Agrees (2890879541/20231600000 : ℝ) (146217796304239/1000000000000000 : ℝ) (48977881935/109333286086 : ℝ) (535491277748568625641/1000000000000000000000 : ℝ) (5591/5000 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  apply Implicit.reaches <;> norm_num

def claim6 : Prop :=
  Implicit.Agrees (4797665839/20231600000 : ℝ) (242661140470781/1000000000000000 : ℝ) (67608297535/109333286086 : ℝ) (739183733618156359801/1000000000000000000000 : ℝ) (5591/5000 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  apply Implicit.reaches <;> norm_num

def claim7 : Prop :=
  Implicit.Agrees (7780902899/20231600000 : ℝ) (393550287728521/1000000000000000 : ℝ) (93325430075/109333286086 : ℝ) (204071518909779268729/200000000000000000000 : ℝ) (5591/5000 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  apply Implicit.reaches <;> norm_num

def claim8 : Prop :=
  Implicit.Agrees (12913084581/20231600000 : ℝ) (653130905022399/1000000000000000 : ℝ) (125892541175/109333286086 : ℝ) (275284904407596191821/200000000000000000000 : ℝ) (5591/5000 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  apply Implicit.reaches <;> norm_num

def claim9 : Prop :=
  Implicit.Agrees (20942570961/20231600000 : ℝ) (1059254296636419/1000000000000000 : ℝ) (173780082875/109333286086 : ℝ) (75999790068084657509/40000000000000000000 : ℝ) (5591/5000 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  apply Implicit.reaches <;> norm_num

def claim10 : Prop :=
  Implicit.Agrees (1390240663/809264000 : ℝ) (70316982493877/40000000000000 : ℝ) (251188643155/109333286086 : ℝ) (2746327978361978064133/1000000000000000000000 : ℝ) (5591/5000 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  apply Implicit.reaches <;> norm_num

def claim11 : Prop :=
  Implicit.Agrees (450941269/161852800 : ℝ) (22808158444751/8000000000000 : ℝ) (363078054775/109333286086 : ℝ) (793930336685269067213/200000000000000000000 : ℝ) (5591/5000 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  apply Implicit.reaches <;> norm_num

def claim12 : Prop :=
  Implicit.Agrees (91417637923/20231600000 : ℝ) (4623812708507417/1000000000000000 : ℝ) (512861383995/109333286086 : ℝ) (5607282041878723659357/1000000000000000000000 : ℝ) (5591/5000 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  apply Implicit.reaches <;> norm_num

def claim13 : Prop :=
  Implicit.Agrees (30343103001/4046320000 : ℝ) (1534723806687579/200000000000000 : ℝ) (776247116625/109333286086 : ℝ) (339478592301574927119/40000000000000000000 : ℝ) (5591/5000 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  apply Implicit.reaches <;> norm_num

def claim14 : Prop :=
  Implicit.Agrees (246053754163/20231600000 : ℝ) (12445152831810377/1000000000000000 : ℝ) (1258925411795/109333286086 : ℝ) (13764245220871809378437/1000000000000000000000 : ℝ) (5591/5000 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  apply Implicit.reaches <;> norm_num

def claim15 : Prop :=
  ∀ (p r : ℕ) (a : ℝ), 1 ≤ p → 1 ≤ r → 0 < a →
    Implicit.Fits p r (662262243/20231600000 : ℝ) (33496561988697/1000000000000000 : ℝ) (539260085/2954950944 : ℝ) (13634273975693612241/62500000000000000000 : ℝ) a →
    Implicit.Fits p r (7780902899/20231600000 : ℝ) (393550287728521/1000000000000000 : ℝ) (93325430075/109333184928 : ℝ) (12754458131093884887/12500000000000000000 : ℝ) a →
    Implicit.Fits p r (1390240663/809264000 : ℝ) (70316982493877/40000000000000 : ℝ) (251188643155/109333184928 : ℝ) (171645339836743852299/62500000000000000000 : ℝ) a →
    Implicit.Fits p r (408347589/20231600000 : ℝ) (20653812704031/1000000000000000 : ℝ) (5927598035/36444394976 : ℝ) (12151559477615707809/62500000000000000000 : ℝ) a →
    Implicit.Fits p r (30343103001/4046320000 : ℝ) (1534723806687579/200000000000000 : ℝ) (258749038875/36444394976 : ℝ) (21217392387946977057/2500000000000000000 : ℝ) a →
    False

private theorem check15 : claim15 := by
  unfold claim15
  intro p r a hp hr ha h2 h7 h10 h1 h13
  by_cases h : 2 ≤ p
  · exfalso
    exact Implicit.tail h hr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2 h7
  by_cases k : 2 ≤ r
  · exfalso
    exact Implicit.tail hp k (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2 h10
  have ep : p=1 := by omega
  have er : r=1 := by omega
  subst p
  subst r
  exact check0 a ha.le (Implicit.simple (by norm_num) (by norm_num) h1) (Implicit.simple (by norm_num) (by norm_num) h13)

def claim16 : Prop :=
  ∀ (p r : ℕ) (a : ℝ), 1 ≤ p → 1 ≤ r → 0 < a →
    Implicit.Fits p r (662262243/20231600000 : ℝ) (33496561988697/1000000000000000 : ℝ) (539260085/2954953678 : ℝ) (218148585447843006047/1000000000000000000000 : ℝ) a →
    Implicit.Fits p r (7780902899/20231600000 : ℝ) (393550287728521/1000000000000000 : ℝ) (93325430075/109333286086 : ℝ) (204071518909779268729/200000000000000000000 : ℝ) a →
    Implicit.Fits p r (1390240663/809264000 : ℝ) (70316982493877/40000000000000 : ℝ) (251188643155/109333286086 : ℝ) (2746327978361978064133/1000000000000000000000 : ℝ) a →
    p = 1 ∧ r = 1

private theorem check16 : claim16 := by
  unfold claim16
  intro p r a hp hr ha h2 h7 h10
  by_cases h : 2 ≤ p
  · exfalso
    exact Implicit.tail h hr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2 h7
  by_cases k : 2 ≤ r
  · exfalso
    exact Implicit.tail hp k (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2 h10
  omega

theorem constraints : ((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ claim7))) ∧ (((claim8 ∧ claim9) ∧ (claim10 ∧ claim11)) ∧ ((claim12 ∧ claim13) ∧ (claim14 ∧ (claim15 ∧ claim16))))) :=
  ⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, check7⟩⟩⟩, ⟨⟨⟨check8, check9⟩, ⟨check10, check11⟩⟩, ⟨⟨check12, check13⟩, ⟨check14, ⟨check15, check16⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Implicit.normalize
#print axioms Implicit.cut
#print axioms Implicit.monotone
#print axioms Implicit.crossing
#print axioms Implicit.shared
#print axioms Implicit.calibrated
#print axioms Implicit.corners
#print axioms Implicit.incompatible
#print axioms Implicit.reaches
#print axioms Implicit.exponents
#print axioms Implicit.simple
#print axioms Implicit.tail
