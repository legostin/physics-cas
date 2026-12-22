-- Refutations of compiled log inequalities by exact products.
-- The input translation, sign coverage and compatible fits are external.
import PhysicsCAS.Optics
set_option exponentiation.threshold 4096

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

private theorem rule0 (c0 c1 c2 : ℚ) (gap : c0 * c1 * c2 < 1) :
    ∀ z0 z1 z2 z3 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3) c0 →
    Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3) c1 →
    Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2) c2 →
    False := by
  intro z0 z1 z2 z3 h0 h1 h2
  exact Optics.impossible ((h0.join h1).join h2) (by ring) gap

def claim0 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2) (189931/273181) →
  False

private theorem check0 : claim0 := by
  unfold claim0
  exact rule0 (237667/296867) (722081/1081721) (189931/273181) (by norm_num)

def claim1 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2) (62895311/43626061) →
  False

private theorem check1 : claim1 := by
  unfold claim1
  exact rule0 (237667/296867) (722081/1081721) (62895311/43626061) (by norm_num)

def claim2 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3) (119809/79769) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2) (189931/273181) →
  False

private theorem check2 : claim2 := by
  unfold claim2
  exact rule0 (237667/296867) (119809/79769) (189931/273181) (by norm_num)

private theorem rule1 (c0 c1 c2 : ℚ) (gap : c0 * c1 * c2 < 1) :
    ∀ z0 z1 z2 z3 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3) c0 →
    Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3) c1 →
    Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2) c2 →
    False := by
  intro z0 z1 z2 z3 h0 h1 h2
  exact Optics.impossible ((h0.join h1).join h2) (by ring) gap

def claim3 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3) (7984609/6383009) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2) (189931/273181) →
  False

private theorem check3 : claim3 := by
  unfold claim3
  exact rule1 (7984609/6383009) (722081/1081721) (189931/273181) (by norm_num)

def claim4 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2) (189931/273181) →
  False

private theorem check4 : claim4 := by
  unfold claim4
  exact rule0 (7984609/6383009) (722081/1081721) (189931/273181) (by norm_num)

def claim5 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3) (119809/79769) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2) (189931/273181) →
  False

private theorem check5 : claim5 := by
  unfold claim5
  exact rule1 (237667/296867) (119809/79769) (189931/273181) (by norm_num)

def claim6 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2) (62895311/43626061) →
  False

private theorem check6 : claim6 := by
  unfold claim6
  exact rule1 (237667/296867) (722081/1081721) (62895311/43626061) (by norm_num)

def claim7 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2) (189931/273181) →
  False

private theorem check7 : claim7 := by
  unfold claim7
  exact rule1 (237667/296867) (722081/1081721) (189931/273181) (by norm_num)

private theorem rule2 (c0 c1 c2 c3 c4 : ℚ) (gap : c0 * c1^2 * c2 * c3^3 * c4^3 < 1) :
    ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) c0 →
    Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) c1 →
    Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) c2 →
    Optics.Bound ((-1 : ℝ) * z1) c3 →
    Optics.Bound ((1 : ℝ) * z3) c4 →
    False := by
  intro z0 z1 z2 z3 z4 h0 h1 h2 h3 h4
  exact Optics.impossible ((((h0.join (h1.repeatRow 2)).join h2).join (h3.repeatRow 3)).join (h4.repeatRow 3)) (by ring) gap

def claim8 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((-1 : ℝ) * z1) (101/125) →
  Optics.Bound ((1 : ℝ) * z3) (101/100) →
  False

private theorem check8 : claim8 := by
  unfold claim8
  exact rule2 (7984609/6383009) (722081/1081721) (62895311/43626061) (101/125) (101/100) (by norm_num)

def claim9 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1) (101/125) →
  Optics.Bound ((1 : ℝ) * z3) (101/100) →
  False

private theorem check9 : claim9 := by
  unfold claim9
  exact rule2 (7984609/6383009) (722081/1081721) (189931/273181) (101/125) (101/100) (by norm_num)

private theorem rule3 (c0 c1 c2 c3 c4 : ℚ) (gap : c0 * c1^2 * c2 * c3^3 * c4^3 < 1) :
    ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) c0 →
    Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) c1 →
    Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) c2 →
    Optics.Bound ((1 : ℝ) * z1) c3 →
    Optics.Bound ((-1 : ℝ) * z3) c4 →
    False := by
  intro z0 z1 z2 z3 z4 h0 h1 h2 h3 h4
  exact Optics.impossible ((((h0.join (h1.repeatRow 2)).join h2).join (h3.repeatRow 3)).join (h4.repeatRow 3)) (by ring) gap

def claim10 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z1) (101/80) →
  Optics.Bound ((-1 : ℝ) * z3) (101/100) →
  False

private theorem check10 : claim10 := by
  unfold claim10
  exact rule3 (237667/296867) (722081/1081721) (189931/273181) (101/80) (101/100) (by norm_num)

def claim11 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((-1 : ℝ) * z1) (101/125) →
  Optics.Bound ((1 : ℝ) * z3) (101/100) →
  False

private theorem check11 : claim11 := by
  unfold claim11
  exact rule2 (237667/296867) (722081/1081721) (62895311/43626061) (101/125) (101/100) (by norm_num)

def claim12 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1) (101/125) →
  Optics.Bound ((1 : ℝ) * z3) (101/100) →
  False

private theorem check12 : claim12 := by
  unfold claim12
  exact rule2 (237667/296867) (722081/1081721) (189931/273181) (101/125) (101/100) (by norm_num)

def claim13 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z1) (101/80) →
  Optics.Bound ((-1 : ℝ) * z3) (101/100) →
  False

private theorem check13 : claim13 := by
  unfold claim13
  exact rule3 (7984609/6383009) (722081/1081721) (189931/273181) (101/80) (101/100) (by norm_num)

def claim14 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (119809/79769) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1) (101/125) →
  Optics.Bound ((1 : ℝ) * z3) (101/100) →
  False

private theorem check14 : claim14 := by
  unfold claim14
  exact rule2 (237667/296867) (119809/79769) (189931/273181) (101/125) (101/100) (by norm_num)

private theorem rule4 (c0 c1 c2 c3 : ℚ) (gap : c0 * c1 * c2 * c3 < 1) :
    ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) c0 →
    Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2) c1 →
    Optics.Bound ((1 : ℝ) * z1) c2 →
    Optics.Bound ((-1 : ℝ) * z3 + (-1 : ℝ) * z4) c3 →
    False := by
  intro z0 z1 z2 z3 z4 h0 h1 h2 h3
  exact Optics.impossible (((h0.join h1).join h2).join h3) (by ring) gap

def claim15 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z1) (101/80) →
  Optics.Bound ((-1 : ℝ) * z3 + (-1 : ℝ) * z4) (101/100) →
  False

private theorem check15 : claim15 := by
  unfold claim15
  exact rule4 (237667/296867) (189931/273181) (101/80) (101/100) (by norm_num)

private theorem rule5 (c0 c1 c2 c3 : ℚ) (gap : c0 * c1 * c2 * c3 < 1) :
    ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) c0 →
    Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2) c1 →
    Optics.Bound ((-1 : ℝ) * z1) c2 →
    Optics.Bound ((1 : ℝ) * z3 + (1 : ℝ) * z4) c3 →
    False := by
  intro z0 z1 z2 z3 z4 h0 h1 h2 h3
  exact Optics.impossible (((h0.join h1).join h2).join h3) (by ring) gap

def claim16 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1) (101/125) →
  Optics.Bound ((1 : ℝ) * z3 + (1 : ℝ) * z4) (101/100) →
  False

private theorem check16 : claim16 := by
  unfold claim16
  exact rule5 (7984609/6383009) (189931/273181) (101/125) (101/100) (by norm_num)

def claim17 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2) (62895311/43626061) →
  Optics.Bound ((-1 : ℝ) * z1) (101/125) →
  Optics.Bound ((1 : ℝ) * z3 + (1 : ℝ) * z4) (101/100) →
  False

private theorem check17 : claim17 := by
  unfold claim17
  exact rule5 (237667/296867) (62895311/43626061) (101/125) (101/100) (by norm_num)

def claim18 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1) (101/125) →
  Optics.Bound ((1 : ℝ) * z3 + (1 : ℝ) * z4) (101/100) →
  False

private theorem check18 : claim18 := by
  unfold claim18
  exact rule5 (237667/296867) (189931/273181) (101/125) (101/100) (by norm_num)

private theorem rule6 (c0 c1 c2 : ℚ) (gap : c0 * c1 * c2 < 1) :
    ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3) c0 →
    Optics.Bound ((-1 : ℝ) * z1) c1 →
    Optics.Bound ((1 : ℝ) * z3) c2 →
    False := by
  intro z0 z1 z2 z3 z4 h0 h1 h2
  exact Optics.impossible ((h0.join h1).join h2) (by ring) gap

def claim19 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1) (101/125) →
  Optics.Bound ((1 : ℝ) * z3) (101/100) →
  False

private theorem check19 : claim19 := by
  unfold claim19
  exact rule6 (722081/1081721) (101/125) (101/100) (by norm_num)

private theorem rule7 (c0 c1 c2 : ℚ) (gap : c0 * c1 * c2 < 1) :
    ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3) c0 →
    Optics.Bound ((1 : ℝ) * z1) c1 →
    Optics.Bound ((-1 : ℝ) * z3) c2 →
    False := by
  intro z0 z1 z2 z3 z4 h0 h1 h2
  exact Optics.impossible ((h0.join h1).join h2) (by ring) gap

def claim20 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1) (101/80) →
  Optics.Bound ((-1 : ℝ) * z3) (101/100) →
  False

private theorem check20 : claim20 := by
  unfold claim20
  exact rule7 (722081/1081721) (101/80) (101/100) (by norm_num)

private theorem rule8 (c0 c1 c2 c3 c4 c5 c6 : ℚ) (gap : c0 * c1^2 * c2 * c3^3 * c4^3 * c5^3 * c6^3 < 1) :
    ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) c0 →
    Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) c1 →
    Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) c2 →
    Optics.Bound ((-1 : ℝ) * z7 + (1 : ℝ) * z8 + (1 : ℝ) * z9) c3 →
    Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z7) c4 →
    Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) c5 →
    Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) c6 →
    False := by
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 h0 h1 h2 h3 h4 h5 h6
  exact Optics.impossible ((((((h0.join (h1.repeatRow 2)).join h2).join (h3.repeatRow 3)).join (h4.repeatRow 3)).join (h5.repeatRow 3)).join (h6.repeatRow 3)) (by ring) gap

def claim21 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((-1 : ℝ) * z7 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (10201/10000) →
  False

private theorem check21 : claim21 := by
  unfold claim21
  exact rule8 (7984609/6383009) (722081/1081721) (62895311/43626061) (237667/296867) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

private theorem rule9 (c0 c1 c2 c3 c4 c5 c6 : ℚ) (gap : c0 * c1^2 * c2 * c3^3 * c4^3 * c5^3 * c6^3 < 1) :
    ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) c0 →
    Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) c1 →
    Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) c2 →
    Optics.Bound ((1 : ℝ) * z7 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) c3 →
    Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z7) c4 →
    Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) c5 →
    Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8 + (1 : ℝ) * z9) c6 →
    False := by
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 h0 h1 h2 h3 h4 h5 h6
  exact Optics.impossible ((((((h0.join (h1.repeatRow 2)).join h2).join (h3.repeatRow 3)).join (h4.repeatRow 3)).join (h5.repeatRow 3)).join (h6.repeatRow 3)) (by ring) gap

def claim22 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (119809/79769) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z7 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (10201/10000) →
  False

private theorem check22 : claim22 := by
  unfold claim22
  exact rule9 (237667/296867) (119809/79769) (189931/273181) (7984609/6383009) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim23 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((-1 : ℝ) * z7 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (7984609/6383009) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (10201/10000) →
  False

private theorem check23 : claim23 := by
  unfold claim23
  exact rule8 (7984609/6383009) (722081/1081721) (62895311/43626061) (7984609/6383009) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim24 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (119809/79769) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z7 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (10201/10000) →
  False

private theorem check24 : claim24 := by
  unfold claim24
  exact rule9 (237667/296867) (119809/79769) (189931/273181) (237667/296867) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim25 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z7 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (10201/10000) →
  False

private theorem check25 : claim25 := by
  unfold claim25
  exact rule8 (7984609/6383009) (722081/1081721) (189931/273181) (237667/296867) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim26 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z7 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z7) (62895311/43626061) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (10201/10000) →
  False

private theorem check26 : claim26 := by
  unfold claim26
  exact rule8 (7984609/6383009) (722081/1081721) (189931/273181) (237667/296867) (62895311/43626061) (10201/10000) (10201/10000) (by norm_num)

def claim27 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z7 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (7984609/6383009) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (10201/10000) →
  False

private theorem check27 : claim27 := by
  unfold claim27
  exact rule8 (7984609/6383009) (722081/1081721) (189931/273181) (7984609/6383009) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim28 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (119809/79769) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((1 : ℝ) * z7 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (10201/10000) →
  False

private theorem check28 : claim28 := by
  unfold claim28
  exact rule9 (237667/296867) (119809/79769) (62895311/43626061) (237667/296867) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim29 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (119809/79769) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((-1 : ℝ) * z7 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (10201/10000) →
  False

private theorem check29 : claim29 := by
  unfold claim29
  exact rule8 (7984609/6383009) (119809/79769) (62895311/43626061) (237667/296867) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim30 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z7 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (10201/10000) →
  False

private theorem check30 : claim30 := by
  unfold claim30
  exact rule9 (237667/296867) (722081/1081721) (189931/273181) (7984609/6383009) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim31 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z7 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z7) (62895311/43626061) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (10201/10000) →
  False

private theorem check31 : claim31 := by
  unfold claim31
  exact rule9 (237667/296867) (722081/1081721) (189931/273181) (237667/296867) (62895311/43626061) (10201/10000) (10201/10000) (by norm_num)

def claim32 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z7 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (10201/10000) →
  False

private theorem check32 : claim32 := by
  unfold claim32
  exact rule9 (237667/296867) (722081/1081721) (189931/273181) (237667/296867) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim33 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (119809/79769) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z7 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (10201/10000) →
  False

private theorem check33 : claim33 := by
  unfold claim33
  exact rule8 (7984609/6383009) (119809/79769) (189931/273181) (237667/296867) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim34 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((1 : ℝ) * z7 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (10201/10000) →
  False

private theorem check34 : claim34 := by
  unfold claim34
  exact rule9 (237667/296867) (722081/1081721) (62895311/43626061) (7984609/6383009) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim35 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((1 : ℝ) * z7 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z7) (62895311/43626061) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (10201/10000) →
  False

private theorem check35 : claim35 := by
  unfold claim35
  exact rule9 (237667/296867) (722081/1081721) (62895311/43626061) (237667/296867) (62895311/43626061) (10201/10000) (10201/10000) (by norm_num)

def claim36 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((1 : ℝ) * z7 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (10201/10000) →
  False

private theorem check36 : claim36 := by
  unfold claim36
  exact rule9 (237667/296867) (722081/1081721) (62895311/43626061) (237667/296867) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim37 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((-1 : ℝ) * z7 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (10201/10000) →
  False

private theorem check37 : claim37 := by
  unfold claim37
  exact rule8 (237667/296867) (722081/1081721) (62895311/43626061) (237667/296867) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim38 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((-1 : ℝ) * z7 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z7) (62895311/43626061) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (10201/10000) →
  False

private theorem check38 : claim38 := by
  unfold claim38
  exact rule8 (237667/296867) (722081/1081721) (62895311/43626061) (237667/296867) (62895311/43626061) (10201/10000) (10201/10000) (by norm_num)

def claim39 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((-1 : ℝ) * z7 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (7984609/6383009) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (10201/10000) →
  False

private theorem check39 : claim39 := by
  unfold claim39
  exact rule8 (237667/296867) (722081/1081721) (62895311/43626061) (7984609/6383009) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim40 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (119809/79769) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z7 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (10201/10000) →
  False

private theorem check40 : claim40 := by
  unfold claim40
  exact rule9 (7984609/6383009) (119809/79769) (189931/273181) (237667/296867) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim41 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z7 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (10201/10000) →
  False

private theorem check41 : claim41 := by
  unfold claim41
  exact rule8 (237667/296867) (722081/1081721) (189931/273181) (237667/296867) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim42 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z7 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z7) (62895311/43626061) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (10201/10000) →
  False

private theorem check42 : claim42 := by
  unfold claim42
  exact rule8 (237667/296867) (722081/1081721) (189931/273181) (237667/296867) (62895311/43626061) (10201/10000) (10201/10000) (by norm_num)

def claim43 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z7 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (7984609/6383009) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (10201/10000) →
  False

private theorem check43 : claim43 := by
  unfold claim43
  exact rule8 (237667/296867) (722081/1081721) (189931/273181) (7984609/6383009) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim44 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (119809/79769) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((1 : ℝ) * z7 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (10201/10000) →
  False

private theorem check44 : claim44 := by
  unfold claim44
  exact rule9 (7984609/6383009) (119809/79769) (62895311/43626061) (237667/296867) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim45 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (119809/79769) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((-1 : ℝ) * z7 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (10201/10000) →
  False

private theorem check45 : claim45 := by
  unfold claim45
  exact rule8 (237667/296867) (119809/79769) (62895311/43626061) (237667/296867) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim46 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z7 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (10201/10000) →
  False

private theorem check46 : claim46 := by
  unfold claim46
  exact rule9 (7984609/6383009) (722081/1081721) (189931/273181) (7984609/6383009) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim47 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z7 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z7) (62895311/43626061) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (10201/10000) →
  False

private theorem check47 : claim47 := by
  unfold claim47
  exact rule9 (7984609/6383009) (722081/1081721) (189931/273181) (237667/296867) (62895311/43626061) (10201/10000) (10201/10000) (by norm_num)

def claim48 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z7 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (10201/10000) →
  False

private theorem check48 : claim48 := by
  unfold claim48
  exact rule9 (7984609/6383009) (722081/1081721) (189931/273181) (237667/296867) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim49 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (119809/79769) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z7 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (10201/10000) →
  False

private theorem check49 : claim49 := by
  unfold claim49
  exact rule8 (237667/296867) (119809/79769) (189931/273181) (237667/296867) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim50 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((1 : ℝ) * z7 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (10201/10000) →
  False

private theorem check50 : claim50 := by
  unfold claim50
  exact rule9 (7984609/6383009) (722081/1081721) (62895311/43626061) (7984609/6383009) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim51 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (119809/79769) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z7 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (7984609/6383009) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (10201/10000) →
  False

private theorem check51 : claim51 := by
  unfold claim51
  exact rule8 (237667/296867) (119809/79769) (189931/273181) (7984609/6383009) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

def claim52 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((1 : ℝ) * z7 + (-1 : ℝ) * z8 + (-1 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z7) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8 + (1 : ℝ) * z9) (10201/10000) →
  False

private theorem check52 : claim52 := by
  unfold claim52
  exact rule9 (7984609/6383009) (722081/1081721) (62895311/43626061) (237667/296867) (189931/273181) (10201/10000) (10201/10000) (by norm_num)

private theorem rule10 (c0 c1 c2 c3 c4 c5 : ℚ) (gap : c0 * c1^2 * c2 * c3^3 * c4^3 * c5^3 < 1) :
    ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) c0 →
    Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) c1 →
    Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) c2 →
    Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z8) c3 →
    Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) c4 →
    Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8) c5 →
    False := by
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 h0 h1 h2 h3 h4 h5
  exact Optics.impossible (((((h0.join (h1.repeatRow 2)).join h2).join (h3.repeatRow 3)).join (h4.repeatRow 3)).join (h5.repeatRow 3)) (by ring) gap

def claim53 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (119809/79769) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z8) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8) (10201/10000) →
  False

private theorem check53 : claim53 := by
  unfold claim53
  exact rule10 (237667/296867) (119809/79769) (189931/273181) (722081/1081721) (10201/10000) (10201/10000) (by norm_num)

private theorem rule11 (c0 c1 c2 c3 c4 c5 : ℚ) (gap : c0 * c1^2 * c2 * c3^3 * c4^3 * c5^3 < 1) :
    ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) c0 →
    Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) c1 →
    Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) c2 →
    Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z8) c3 →
    Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) c4 →
    Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8) c5 →
    False := by
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 h0 h1 h2 h3 h4 h5
  exact Optics.impossible (((((h0.join (h1.repeatRow 2)).join h2).join (h3.repeatRow 3)).join (h4.repeatRow 3)).join (h5.repeatRow 3)) (by ring) gap

def claim54 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z8) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8) (10201/10000) →
  False

private theorem check54 : claim54 := by
  unfold claim54
  exact rule11 (7984609/6383009) (722081/1081721) (62895311/43626061) (722081/1081721) (10201/10000) (10201/10000) (by norm_num)

def claim55 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (119809/79769) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z8) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8) (10201/10000) →
  False

private theorem check55 : claim55 := by
  unfold claim55
  exact rule10 (237667/296867) (119809/79769) (62895311/43626061) (722081/1081721) (10201/10000) (10201/10000) (by norm_num)

def claim56 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z8) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8) (10201/10000) →
  False

private theorem check56 : claim56 := by
  unfold claim56
  exact rule11 (7984609/6383009) (722081/1081721) (189931/273181) (722081/1081721) (10201/10000) (10201/10000) (by norm_num)

def claim57 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z8) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8) (10201/10000) →
  False

private theorem check57 : claim57 := by
  unfold claim57
  exact rule10 (237667/296867) (722081/1081721) (189931/273181) (722081/1081721) (10201/10000) (10201/10000) (by norm_num)

def claim58 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z8) (119809/79769) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8) (10201/10000) →
  False

private theorem check58 : claim58 := by
  unfold claim58
  exact rule10 (237667/296867) (722081/1081721) (189931/273181) (119809/79769) (10201/10000) (10201/10000) (by norm_num)

def claim59 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z8) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8) (10201/10000) →
  False

private theorem check59 : claim59 := by
  unfold claim59
  exact rule10 (237667/296867) (722081/1081721) (62895311/43626061) (722081/1081721) (10201/10000) (10201/10000) (by norm_num)

def claim60 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (119809/79769) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z8) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8) (10201/10000) →
  False

private theorem check60 : claim60 := by
  unfold claim60
  exact rule11 (7984609/6383009) (119809/79769) (189931/273181) (722081/1081721) (10201/10000) (10201/10000) (by norm_num)

def claim61 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (119809/79769) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z8) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8) (10201/10000) →
  False

private theorem check61 : claim61 := by
  unfold claim61
  exact rule10 (7984609/6383009) (119809/79769) (189931/273181) (722081/1081721) (10201/10000) (10201/10000) (by norm_num)

def claim62 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z8) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8) (10201/10000) →
  False

private theorem check62 : claim62 := by
  unfold claim62
  exact rule11 (237667/296867) (722081/1081721) (62895311/43626061) (722081/1081721) (10201/10000) (10201/10000) (by norm_num)

def claim63 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z8) (119809/79769) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8) (10201/10000) →
  False

private theorem check63 : claim63 := by
  unfold claim63
  exact rule11 (237667/296867) (722081/1081721) (189931/273181) (119809/79769) (10201/10000) (10201/10000) (by norm_num)

def claim64 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z8) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8) (10201/10000) →
  False

private theorem check64 : claim64 := by
  unfold claim64
  exact rule11 (237667/296867) (722081/1081721) (189931/273181) (722081/1081721) (10201/10000) (10201/10000) (by norm_num)

def claim65 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z8) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8) (10201/10000) →
  False

private theorem check65 : claim65 := by
  unfold claim65
  exact rule10 (7984609/6383009) (722081/1081721) (189931/273181) (722081/1081721) (10201/10000) (10201/10000) (by norm_num)

def claim66 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (119809/79769) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z8) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8) (10201/10000) →
  False

private theorem check66 : claim66 := by
  unfold claim66
  exact rule11 (237667/296867) (119809/79769) (62895311/43626061) (722081/1081721) (10201/10000) (10201/10000) (by norm_num)

def claim67 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z8) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (1 : ℝ) * z8) (10201/10000) →
  False

private theorem check67 : claim67 := by
  unfold claim67
  exact rule10 (7984609/6383009) (722081/1081721) (62895311/43626061) (722081/1081721) (10201/10000) (10201/10000) (by norm_num)

def claim68 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (119809/79769) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z8) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (-1 : ℝ) * z8) (10201/10000) →
  False

private theorem check68 : claim68 := by
  unfold claim68
  exact rule11 (237667/296867) (119809/79769) (189931/273181) (722081/1081721) (10201/10000) (10201/10000) (by norm_num)

private theorem rule12 (c0 c1 c2 c3 c4 : ℚ) (gap : c0 * c1 * c2 * c3 * c4 < 1) :
    ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) c0 →
    Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2) c1 →
    Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z8) c2 →
    Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) c3 →
    Optics.Bound ((-1 : ℝ) * z3 + (-1 : ℝ) * z4 + (1 : ℝ) * z8) c4 →
    False := by
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 h0 h1 h2 h3 h4
  exact Optics.impossible ((((h0.join h1).join h2).join h3).join h4) (by ring) gap

def claim69 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z8) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (-1 : ℝ) * z4 + (1 : ℝ) * z8) (10201/10000) →
  False

private theorem check69 : claim69 := by
  unfold claim69
  exact rule12 (237667/296867) (189931/273181) (722081/1081721) (10201/10000) (10201/10000) (by norm_num)

def claim70 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z8) (119809/79769) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (-1 : ℝ) * z4 + (1 : ℝ) * z8) (10201/10000) →
  False

private theorem check70 : claim70 := by
  unfold claim70
  exact rule12 (237667/296867) (189931/273181) (119809/79769) (10201/10000) (10201/10000) (by norm_num)

def claim71 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2) (62895311/43626061) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z8) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (-1 : ℝ) * z4 + (1 : ℝ) * z8) (10201/10000) →
  False

private theorem check71 : claim71 := by
  unfold claim71
  exact rule12 (237667/296867) (62895311/43626061) (722081/1081721) (10201/10000) (10201/10000) (by norm_num)

private theorem rule13 (c0 c1 c2 c3 c4 : ℚ) (gap : c0 * c1 * c2 * c3 * c4 < 1) :
    ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) c0 →
    Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2) c1 →
    Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z8) c2 →
    Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) c3 →
    Optics.Bound ((1 : ℝ) * z3 + (1 : ℝ) * z4 + (-1 : ℝ) * z8) c4 →
    False := by
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 h0 h1 h2 h3 h4
  exact Optics.impossible ((((h0.join h1).join h2).join h3).join h4) (by ring) gap

def claim72 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z8) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (1 : ℝ) * z4 + (-1 : ℝ) * z8) (10201/10000) →
  False

private theorem check72 : claim72 := by
  unfold claim72
  exact rule13 (7984609/6383009) (189931/273181) (722081/1081721) (10201/10000) (10201/10000) (by norm_num)

def claim73 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z6 + (-1 : ℝ) * z8) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((-1 : ℝ) * z3 + (-1 : ℝ) * z4 + (1 : ℝ) * z8) (10201/10000) →
  False

private theorem check73 : claim73 := by
  unfold claim73
  exact rule12 (7984609/6383009) (189931/273181) (722081/1081721) (10201/10000) (10201/10000) (by norm_num)

def claim74 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2) (62895311/43626061) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z8) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (1 : ℝ) * z4 + (-1 : ℝ) * z8) (10201/10000) →
  False

private theorem check74 : claim74 := by
  unfold claim74
  exact rule13 (237667/296867) (62895311/43626061) (722081/1081721) (10201/10000) (10201/10000) (by norm_num)

def claim75 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z8) (119809/79769) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (1 : ℝ) * z4 + (-1 : ℝ) * z8) (10201/10000) →
  False

private theorem check75 : claim75 := by
  unfold claim75
  exact rule13 (237667/296867) (189931/273181) (119809/79769) (10201/10000) (10201/10000) (by norm_num)

def claim76 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z6 + (1 : ℝ) * z8) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z6) (10201/10000) →
  Optics.Bound ((1 : ℝ) * z3 + (1 : ℝ) * z4 + (-1 : ℝ) * z8) (10201/10000) →
  False

private theorem check76 : claim76 := by
  unfold claim76
  exact rule13 (237667/296867) (189931/273181) (722081/1081721) (10201/10000) (10201/10000) (by norm_num)

theorem constraints : ((((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ (claim7 ∧ claim8)))) ∧ (((claim9 ∧ claim10) ∧ (claim11 ∧ (claim12 ∧ claim13))) ∧ ((claim14 ∧ claim15) ∧ (claim16 ∧ (claim17 ∧ claim18))))) ∧ ((((claim19 ∧ claim20) ∧ (claim21 ∧ claim22)) ∧ ((claim23 ∧ claim24) ∧ (claim25 ∧ (claim26 ∧ claim27)))) ∧ (((claim28 ∧ claim29) ∧ (claim30 ∧ (claim31 ∧ claim32))) ∧ ((claim33 ∧ claim34) ∧ (claim35 ∧ (claim36 ∧ claim37)))))) ∧ (((((claim38 ∧ claim39) ∧ (claim40 ∧ claim41)) ∧ ((claim42 ∧ claim43) ∧ (claim44 ∧ (claim45 ∧ claim46)))) ∧ (((claim47 ∧ claim48) ∧ (claim49 ∧ (claim50 ∧ claim51))) ∧ ((claim52 ∧ claim53) ∧ (claim54 ∧ (claim55 ∧ claim56))))) ∧ ((((claim57 ∧ claim58) ∧ (claim59 ∧ (claim60 ∧ claim61))) ∧ ((claim62 ∧ claim63) ∧ (claim64 ∧ (claim65 ∧ claim66)))) ∧ (((claim67 ∧ claim68) ∧ (claim69 ∧ (claim70 ∧ claim71))) ∧ ((claim72 ∧ claim73) ∧ (claim74 ∧ (claim75 ∧ claim76))))))) :=
  ⟨⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, ⟨check7, check8⟩⟩⟩⟩, ⟨⟨⟨check9, check10⟩, ⟨check11, ⟨check12, check13⟩⟩⟩, ⟨⟨check14, check15⟩, ⟨check16, ⟨check17, check18⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check19, check20⟩, ⟨check21, check22⟩⟩, ⟨⟨check23, check24⟩, ⟨check25, ⟨check26, check27⟩⟩⟩⟩, ⟨⟨⟨check28, check29⟩, ⟨check30, ⟨check31, check32⟩⟩⟩, ⟨⟨check33, check34⟩, ⟨check35, ⟨check36, check37⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check38, check39⟩, ⟨check40, check41⟩⟩, ⟨⟨check42, check43⟩, ⟨check44, ⟨check45, check46⟩⟩⟩⟩, ⟨⟨⟨check47, check48⟩, ⟨check49, ⟨check50, check51⟩⟩⟩, ⟨⟨check52, check53⟩, ⟨check54, ⟨check55, check56⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check57, check58⟩, ⟨check59, ⟨check60, check61⟩⟩⟩, ⟨⟨check62, check63⟩, ⟨check64, ⟨check65, check66⟩⟩⟩⟩, ⟨⟨⟨check67, check68⟩, ⟨check69, ⟨check70, check71⟩⟩⟩, ⟨⟨check72, check73⟩, ⟨check74, ⟨check75, check76⟩⟩⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Optics.axial
#print axioms Optics.reduce
#print axioms Optics.realize
#print axioms Optics.reflect
#print axioms Optics.paired
#print axioms Optics.gap
#print axioms Optics.exponents
#print axioms Optics.rigidity
#print axioms Optics.Bound.join
#print axioms Optics.Bound.repeatRow
#print axioms Optics.impossible
