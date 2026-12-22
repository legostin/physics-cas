-- Refutations of compiled log inequalities by exact products.
-- The input translation, sign coverage and compatible fits are external.
import PhysicsCAS.Optics
set_option exponentiation.threshold 4096

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (1000000/998001 : ℚ)^540 < (3557807255364301341865636526841313081/1199142658173311359398524012894153401 : ℚ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

private theorem rule0 (c0 c1 c2 : ℚ) (gap : c0 * c1 * c2 < 1) :
    ∀ z0 z1 z2 z3 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3) c0 →
    Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3) c1 →
    Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2) c2 →
    False := by
  intro z0 z1 z2 z3 h0 h1 h2
  exact Optics.impossible ((h0.join h1).join h2) (by ring) gap

def claim1 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2) (189931/273181) →
  False

private theorem check1 : claim1 := by
  unfold claim1
  exact rule0 (237667/296867) (722081/1081721) (189931/273181) (by norm_num)

def claim2 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2) (62895311/43626061) →
  False

private theorem check2 : claim2 := by
  unfold claim2
  exact rule0 (237667/296867) (722081/1081721) (62895311/43626061) (by norm_num)

def claim3 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3) (119809/79769) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2) (189931/273181) →
  False

private theorem check3 : claim3 := by
  unfold claim3
  exact rule0 (237667/296867) (119809/79769) (189931/273181) (by norm_num)

private theorem rule1 (c0 c1 c2 : ℚ) (gap : c0 * c1 * c2 < 1) :
    ∀ z0 z1 z2 z3 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3) c0 →
    Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3) c1 →
    Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2) c2 →
    False := by
  intro z0 z1 z2 z3 h0 h1 h2
  exact Optics.impossible ((h0.join h1).join h2) (by ring) gap

def claim4 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3) (7984609/6383009) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2) (189931/273181) →
  False

private theorem check4 : claim4 := by
  unfold claim4
  exact rule1 (7984609/6383009) (722081/1081721) (189931/273181) (by norm_num)

def claim5 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2) (189931/273181) →
  False

private theorem check5 : claim5 := by
  unfold claim5
  exact rule0 (7984609/6383009) (722081/1081721) (189931/273181) (by norm_num)

def claim6 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3) (119809/79769) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2) (189931/273181) →
  False

private theorem check6 : claim6 := by
  unfold claim6
  exact rule1 (237667/296867) (119809/79769) (189931/273181) (by norm_num)

def claim7 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2) (62895311/43626061) →
  False

private theorem check7 : claim7 := by
  unfold claim7
  exact rule1 (237667/296867) (722081/1081721) (62895311/43626061) (by norm_num)

def claim8 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2) (189931/273181) →
  False

private theorem check8 : claim8 := by
  unfold claim8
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

def claim9 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((-1 : ℝ) * z1) (25/31) →
  Optics.Bound ((1 : ℝ) * z3) (101/100) →
  False

private theorem check9 : claim9 := by
  unfold claim9
  exact rule2 (7984609/6383009) (722081/1081721) (62895311/43626061) (25/31) (101/100) (by norm_num)

def claim10 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1) (25/31) →
  Optics.Bound ((1 : ℝ) * z3) (101/100) →
  False

private theorem check10 : claim10 := by
  unfold claim10
  exact rule2 (7984609/6383009) (722081/1081721) (189931/273181) (25/31) (101/100) (by norm_num)

private theorem rule3 (c0 c1 c2 c3 c4 : ℚ) (gap : c0 * c1^2 * c2 * c3^3 * c4^3 < 1) :
    ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) c0 →
    Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) c1 →
    Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) c2 →
    Optics.Bound ((1 : ℝ) * z1) c3 →
    Optics.Bound ((-1 : ℝ) * z3) c4 →
    False := by
  intro z0 z1 z2 z3 z4 h0 h1 h2 h3 h4
  exact Optics.impossible ((((h0.join (h1.repeatRow 2)).join h2).join (h3.repeatRow 3)).join (h4.repeatRow 3)) (by ring) gap

def claim11 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z1) (63/50) →
  Optics.Bound ((-1 : ℝ) * z3) (100/99) →
  False

private theorem check11 : claim11 := by
  unfold claim11
  exact rule3 (237667/296867) (722081/1081721) (189931/273181) (63/50) (100/99) (by norm_num)

def claim12 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (62895311/43626061) →
  Optics.Bound ((-1 : ℝ) * z1) (25/31) →
  Optics.Bound ((1 : ℝ) * z3) (101/100) →
  False

private theorem check12 : claim12 := by
  unfold claim12
  exact rule2 (237667/296867) (722081/1081721) (62895311/43626061) (25/31) (101/100) (by norm_num)

def claim13 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1) (25/31) →
  Optics.Bound ((1 : ℝ) * z3) (101/100) →
  False

private theorem check13 : claim13 := by
  unfold claim13
  exact rule2 (237667/296867) (722081/1081721) (189931/273181) (25/31) (101/100) (by norm_num)

def claim14 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1 : ℝ) * z4) (7984609/6383009) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1 : ℝ) * z4) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z1) (63/50) →
  Optics.Bound ((-1 : ℝ) * z3) (100/99) →
  False

private theorem check14 : claim14 := by
  unfold claim14
  exact rule3 (7984609/6383009) (722081/1081721) (189931/273181) (63/50) (100/99) (by norm_num)

def claim15 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1 : ℝ) * z4) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1 : ℝ) * z4) (119809/79769) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z4) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1) (25/31) →
  Optics.Bound ((1 : ℝ) * z3) (101/100) →
  False

private theorem check15 : claim15 := by
  unfold claim15
  exact rule2 (237667/296867) (119809/79769) (189931/273181) (25/31) (101/100) (by norm_num)

private theorem rule4 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℚ) (gap : c0^2 * c1 * c2 * c3 * c4 * c5^2 * c6 * c7^3 * c8^3 < 1) :
    ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1/2 : ℝ) * z5 + (-1/2 : ℝ) * z9) c0 →
    Optics.Bound ((-1/2 : ℝ) * z6 + (-1/2 : ℝ) * z8) c1 →
    Optics.Bound ((1/2 : ℝ) * z4 + (1/2 : ℝ) * z9) c2 →
    Optics.Bound ((-1/2 : ℝ) * z6 + (-1/2 : ℝ) * z7) c3 →
    Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1/2 : ℝ) * z5 + (1/2 : ℝ) * z9) c4 →
    Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1/2 : ℝ) * z6 + (-1/2 : ℝ) * z7) c5 →
    Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1/2 : ℝ) * z4 + (1/2 : ℝ) * z8) c6 →
    Optics.Bound ((-1 : ℝ) * z1) c7 →
    Optics.Bound ((1 : ℝ) * z3 + (1/2 : ℝ) * z5 + (1/2 : ℝ) * z7) c8 →
    False := by
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact Optics.impossible (((((((((h0.repeatRow 2).join h1).join h2).join h3).join h4).join (h5.repeatRow 2)).join h6).join (h7.repeatRow 3)).join (h8.repeatRow 3)) (by ring) gap

def claim16 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1/2 : ℝ) * z5 + (-1/2 : ℝ) * z9) (1000/999) →
  Optics.Bound ((-1/2 : ℝ) * z6 + (-1/2 : ℝ) * z8) (1000/999) →
  Optics.Bound ((1/2 : ℝ) * z4 + (1/2 : ℝ) * z9) (1001/1000) →
  Optics.Bound ((-1/2 : ℝ) * z6 + (-1/2 : ℝ) * z7) (1000/999) →
  Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1/2 : ℝ) * z5 + (1/2 : ℝ) * z9) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1/2 : ℝ) * z6 + (-1/2 : ℝ) * z7) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1/2 : ℝ) * z4 + (1/2 : ℝ) * z8) (62895311/43626061) →
  Optics.Bound ((-1 : ℝ) * z1) (25/31) →
  Optics.Bound ((1 : ℝ) * z3 + (1/2 : ℝ) * z5 + (1/2 : ℝ) * z7) (101/100) →
  False

private theorem check16 : claim16 := by
  unfold claim16
  exact rule4 (1000/999) (1000/999) (1001/1000) (1000/999) (7984609/6383009) (722081/1081721) (62895311/43626061) (25/31) (101/100) (by norm_num)

def claim17 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1/2 : ℝ) * z5 + (-1/2 : ℝ) * z9) (1000/999) →
  Optics.Bound ((-1/2 : ℝ) * z6 + (-1/2 : ℝ) * z8) (1000/999) →
  Optics.Bound ((1/2 : ℝ) * z4 + (1/2 : ℝ) * z9) (1001/1000) →
  Optics.Bound ((-1/2 : ℝ) * z6 + (-1/2 : ℝ) * z7) (1000/999) →
  Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1/2 : ℝ) * z5 + (1/2 : ℝ) * z9) (7984609/6383009) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1/2 : ℝ) * z6 + (-1/2 : ℝ) * z7) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1/2 : ℝ) * z4 + (1/2 : ℝ) * z8) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1) (25/31) →
  Optics.Bound ((1 : ℝ) * z3 + (1/2 : ℝ) * z5 + (1/2 : ℝ) * z7) (101/100) →
  False

private theorem check17 : claim17 := by
  unfold claim17
  exact rule4 (1000/999) (1000/999) (1001/1000) (1000/999) (7984609/6383009) (722081/1081721) (189931/273181) (25/31) (101/100) (by norm_num)

private theorem rule5 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℚ) (gap : c0^2 * c1 * c2 * c3 * c4 * c5^2 * c6 * c7^3 * c8^3 < 1) :
    ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1/2 : ℝ) * z5 + (1/2 : ℝ) * z9) c0 →
    Optics.Bound ((1/2 : ℝ) * z6 + (1/2 : ℝ) * z8) c1 →
    Optics.Bound ((-1/2 : ℝ) * z4 + (-1/2 : ℝ) * z9) c2 →
    Optics.Bound ((1/2 : ℝ) * z6 + (1/2 : ℝ) * z7) c3 →
    Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1/2 : ℝ) * z5 + (-1/2 : ℝ) * z9) c4 →
    Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1/2 : ℝ) * z6 + (1/2 : ℝ) * z7) c5 →
    Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1/2 : ℝ) * z4 + (-1/2 : ℝ) * z8) c6 →
    Optics.Bound ((1 : ℝ) * z1) c7 →
    Optics.Bound ((-1 : ℝ) * z3 + (-1/2 : ℝ) * z5 + (-1/2 : ℝ) * z7) c8 →
    False := by
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact Optics.impossible (((((((((h0.repeatRow 2).join h1).join h2).join h3).join h4).join (h5.repeatRow 2)).join h6).join (h7.repeatRow 3)).join (h8.repeatRow 3)) (by ring) gap

def claim18 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1/2 : ℝ) * z5 + (1/2 : ℝ) * z9) (1001/1000) →
  Optics.Bound ((1/2 : ℝ) * z6 + (1/2 : ℝ) * z8) (1001/1000) →
  Optics.Bound ((-1/2 : ℝ) * z4 + (-1/2 : ℝ) * z9) (1000/999) →
  Optics.Bound ((1/2 : ℝ) * z6 + (1/2 : ℝ) * z7) (1001/1000) →
  Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1/2 : ℝ) * z5 + (-1/2 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1/2 : ℝ) * z6 + (1/2 : ℝ) * z7) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1/2 : ℝ) * z4 + (-1/2 : ℝ) * z8) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z1) (63/50) →
  Optics.Bound ((-1 : ℝ) * z3 + (-1/2 : ℝ) * z5 + (-1/2 : ℝ) * z7) (100/99) →
  False

private theorem check18 : claim18 := by
  unfold claim18
  exact rule5 (1001/1000) (1001/1000) (1000/999) (1001/1000) (237667/296867) (722081/1081721) (189931/273181) (63/50) (100/99) (by norm_num)

def claim19 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1/2 : ℝ) * z5 + (-1/2 : ℝ) * z9) (1000/999) →
  Optics.Bound ((-1/2 : ℝ) * z6 + (-1/2 : ℝ) * z8) (1000/999) →
  Optics.Bound ((1/2 : ℝ) * z4 + (1/2 : ℝ) * z9) (1001/1000) →
  Optics.Bound ((-1/2 : ℝ) * z6 + (-1/2 : ℝ) * z7) (1000/999) →
  Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1/2 : ℝ) * z5 + (1/2 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1/2 : ℝ) * z6 + (-1/2 : ℝ) * z7) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1/2 : ℝ) * z4 + (1/2 : ℝ) * z8) (62895311/43626061) →
  Optics.Bound ((-1 : ℝ) * z1) (25/31) →
  Optics.Bound ((1 : ℝ) * z3 + (1/2 : ℝ) * z5 + (1/2 : ℝ) * z7) (101/100) →
  False

private theorem check19 : claim19 := by
  unfold claim19
  exact rule4 (1000/999) (1000/999) (1001/1000) (1000/999) (237667/296867) (722081/1081721) (62895311/43626061) (25/31) (101/100) (by norm_num)

def claim20 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1/2 : ℝ) * z5 + (-1/2 : ℝ) * z9) (1000/999) →
  Optics.Bound ((-1/2 : ℝ) * z6 + (-1/2 : ℝ) * z8) (1000/999) →
  Optics.Bound ((1/2 : ℝ) * z4 + (1/2 : ℝ) * z9) (1001/1000) →
  Optics.Bound ((-1/2 : ℝ) * z6 + (-1/2 : ℝ) * z7) (1000/999) →
  Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1/2 : ℝ) * z5 + (1/2 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1/2 : ℝ) * z6 + (-1/2 : ℝ) * z7) (722081/1081721) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1/2 : ℝ) * z4 + (1/2 : ℝ) * z8) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1) (25/31) →
  Optics.Bound ((1 : ℝ) * z3 + (1/2 : ℝ) * z5 + (1/2 : ℝ) * z7) (101/100) →
  False

private theorem check20 : claim20 := by
  unfold claim20
  exact rule4 (1000/999) (1000/999) (1001/1000) (1000/999) (237667/296867) (722081/1081721) (189931/273181) (25/31) (101/100) (by norm_num)

def claim21 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((1/2 : ℝ) * z5 + (1/2 : ℝ) * z9) (1001/1000) →
  Optics.Bound ((1/2 : ℝ) * z6 + (1/2 : ℝ) * z8) (1001/1000) →
  Optics.Bound ((-1/2 : ℝ) * z4 + (-1/2 : ℝ) * z9) (1000/999) →
  Optics.Bound ((1/2 : ℝ) * z6 + (1/2 : ℝ) * z7) (1001/1000) →
  Optics.Bound ((-1 : ℝ) * z2 + (1 : ℝ) * z3 + (1/2 : ℝ) * z5 + (-1/2 : ℝ) * z9) (7984609/6383009) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z3 + (-1/2 : ℝ) * z6 + (1/2 : ℝ) * z7) (722081/1081721) →
  Optics.Bound ((-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1/2 : ℝ) * z4 + (-1/2 : ℝ) * z8) (189931/273181) →
  Optics.Bound ((1 : ℝ) * z1) (63/50) →
  Optics.Bound ((-1 : ℝ) * z3 + (-1/2 : ℝ) * z5 + (-1/2 : ℝ) * z7) (100/99) →
  False

private theorem check21 : claim21 := by
  unfold claim21
  exact rule5 (1001/1000) (1001/1000) (1000/999) (1001/1000) (7984609/6383009) (722081/1081721) (189931/273181) (63/50) (100/99) (by norm_num)

def claim22 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 : ℝ, Optics.Bound ((-1/2 : ℝ) * z5 + (-1/2 : ℝ) * z9) (1000/999) →
  Optics.Bound ((-1/2 : ℝ) * z6 + (-1/2 : ℝ) * z8) (1000/999) →
  Optics.Bound ((1/2 : ℝ) * z4 + (1/2 : ℝ) * z9) (1001/1000) →
  Optics.Bound ((-1/2 : ℝ) * z6 + (-1/2 : ℝ) * z7) (1000/999) →
  Optics.Bound ((1 : ℝ) * z2 + (-1 : ℝ) * z3 + (-1/2 : ℝ) * z5 + (1/2 : ℝ) * z9) (237667/296867) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z3 + (1/2 : ℝ) * z6 + (-1/2 : ℝ) * z7) (119809/79769) →
  Optics.Bound ((1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1/2 : ℝ) * z4 + (1/2 : ℝ) * z8) (189931/273181) →
  Optics.Bound ((-1 : ℝ) * z1) (25/31) →
  Optics.Bound ((1 : ℝ) * z3 + (1/2 : ℝ) * z5 + (1/2 : ℝ) * z7) (101/100) →
  False

private theorem check22 : claim22 := by
  unfold claim22
  exact rule4 (1000/999) (1000/999) (1001/1000) (1000/999) (237667/296867) (119809/79769) (189931/273181) (25/31) (101/100) (by norm_num)

theorem constraints : ((((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) ∧ ((claim5 ∧ (claim6 ∧ claim7)) ∧ (claim8 ∧ (claim9 ∧ claim10)))) ∧ (((claim11 ∧ (claim12 ∧ claim13)) ∧ (claim14 ∧ (claim15 ∧ claim16))) ∧ ((claim17 ∧ (claim18 ∧ claim19)) ∧ (claim20 ∧ (claim21 ∧ claim22))))) :=
  ⟨⟨⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩, ⟨⟨check5, ⟨check6, check7⟩⟩, ⟨check8, ⟨check9, check10⟩⟩⟩⟩, ⟨⟨⟨check11, ⟨check12, check13⟩⟩, ⟨check14, ⟨check15, check16⟩⟩⟩, ⟨⟨check17, ⟨check18, check19⟩⟩, ⟨check20, ⟨check21, check22⟩⟩⟩⟩⟩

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
