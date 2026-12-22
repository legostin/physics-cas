-- Passive sample inequalities. Matrix assembly and time indexing are external.
import PhysicsCAS.Passive

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ (a b e : ℝ) (y0 y1 : ℕ → ℝ), 0 ≤ e →
  Passive.Follows a b y0 →
  Passive.Follows a b y1 →
  |(5/4 : ℝ) - y0 0| ≤ e →
  |(-33/32 : ℝ) - y0 1| ≤ e →
  |(-141/128 : ℝ) - y0 2| ≤ e →
  |(-15/64 : ℝ) - y0 3| ≤ e →
  |(-1/2 : ℝ) - y1 0| ≤ e →
  |(5/4 : ℝ) - y1 1| ≤ e →
  |(-1/32 : ℝ) - y1 2| ≤ e →
  |(-137/128 : ℝ) - y1 3| ≤ e →
  |(35/128 : ℝ) - y1 4| ≤ e →
  (4325/14357 : ℝ) ≤ e

private theorem check0 : claim0 := by
  unfold claim0
  intro a b e y0 y1 he f0 f1 d0_0 d0_1 d0_2 d0_3 d1_0 d1_1 d1_2 d1_3 d1_4
  obtain ⟨z0,z1,z2,hn,h⟩ := Passive.dependence a b 1 2
  have hee : 0 ≤ e * (|z0| + |z1| + |z2|) := mul_nonneg he hn.le
  have h0 : |(5/4 : ℝ) * z0 + (-33/32 : ℝ) * z1 + (-141/128 : ℝ) * z2| ≤ e * (|z0| + |z1| + |z2|) := by
    have u := Passive.residual (h y0 f0 0) d0_0 d0_1 d0_2
    convert u using 2; ring_nf
  have h1 : |(-33/32 : ℝ) * z0 + (-141/128 : ℝ) * z1 + (-15/64 : ℝ) * z2| ≤ e * (|z0| + |z1| + |z2|) := by
    have u := Passive.residual (h y0 f0 1) d0_1 d0_2 d0_3
    convert u using 2; ring_nf
  have h6 : |(-1/2 : ℝ) * z0 + (5/4 : ℝ) * z1 + (-1/32 : ℝ) * z2| ≤ e * (|z0| + |z1| + |z2|) := by
    have u := Passive.residual (h y1 f1 0) d1_0 d1_1 d1_2
    convert u using 2; ring_nf
  have h7 : |(5/4 : ℝ) * z0 + (-1/32 : ℝ) * z1 + (-137/128 : ℝ) * z2| ≤ e * (|z0| + |z1| + |z2|) := by
    have u := Passive.residual (h y1 f1 1) d1_1 d1_2 d1_3
    convert u using 2; ring_nf
  have h8 : |(-1/32 : ℝ) * z0 + (-137/128 : ℝ) * z1 + (35/128 : ℝ) * z2| ≤ e * (|z0| + |z1| + |z2|) := by
    have u := Passive.residual (h y1 f1 2) d1_2 d1_3 d1_4
    convert u using 2; ring_nf
  apply Passive.floor hn
  apply Passive.cover
  · rw [← abs_of_nonneg (show 0 ≤ (4325/14357 : ℝ) by norm_num), ← abs_mul]
    apply abs_le.mpr
    constructor
    · linear_combination (18896/43071 : ℝ) * (abs_le.mp h1).2 + (6467/43071 : ℝ) * (abs_le.mp h6).2 + (7796/43071 : ℝ) * (abs_le.mp h7).2 + (472/2051 : ℝ) * hee
    · linear_combination (18896/43071 : ℝ) * (abs_le.mp h1).1 + (6467/43071 : ℝ) * (abs_le.mp h6).1 + (7796/43071 : ℝ) * (abs_le.mp h7).1 + (472/2051 : ℝ) * hee
  · rw [← abs_of_nonneg (show 0 ≤ (4325/14357 : ℝ) by norm_num), ← abs_mul]
    apply abs_le.mpr
    constructor
    · linear_combination (51900/2569903 : ℝ) * (abs_le.mp h1).2 + (1678100/7709709 : ℝ) * (abs_le.mp h7).1 + (294100/1101387 : ℝ) * (abs_le.mp h8).2 + (1272403/2569903 : ℝ) * hee
    · linear_combination (51900/2569903 : ℝ) * (abs_le.mp h1).1 + (1678100/7709709 : ℝ) * (abs_le.mp h7).2 + (294100/1101387 : ℝ) * (abs_le.mp h8).1 + (1272403/2569903 : ℝ) * hee
  · rw [← abs_of_nonneg (show 0 ≤ (4325/14357 : ℝ) by norm_num), ← abs_mul]
    apply abs_le.mpr
    constructor
    · linear_combination (4208/14357 : ℝ) * (abs_le.mp h1).2 + (7241/14357 : ℝ) * (abs_le.mp h6).2 + (2908/14357 : ℝ) * (abs_le.mp h7).2
    · linear_combination (4208/14357 : ℝ) * (abs_le.mp h1).1 + (7241/14357 : ℝ) * (abs_le.mp h6).1 + (2908/14357 : ℝ) * (abs_le.mp h7).1
  · rw [← abs_of_nonneg (show 0 ≤ (4325/14357 : ℝ) by norm_num), ← abs_mul]
    apply abs_le.mpr
    constructor
    · linear_combination (2190526/8484987 : ℝ) * (abs_le.mp h0).1 + (802720/25454961 : ℝ) * (abs_le.mp h1).1 + (10726/1212141 : ℝ) * (abs_le.mp h7).1 + (17855417/25454961 : ℝ) * hee
    · linear_combination (2190526/8484987 : ℝ) * (abs_le.mp h0).2 + (802720/25454961 : ℝ) * (abs_le.mp h1).2 + (10726/1212141 : ℝ) * (abs_le.mp h7).2 + (17855417/25454961 : ℝ) * hee

def claim1 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-5/4 : ℝ) * z0 + (33/32 : ℝ) * z1 + (141/128 : ℝ) * z2 + (15/64 : ℝ) * z3 ≤ (1 : ℝ) →
  (33/32 : ℝ) * z0 + (141/128 : ℝ) * z1 + (15/64 : ℝ) * z2 + (-1299/2048 : ℝ) * z3 ≤ (1 : ℝ) →
  (1/2 : ℝ) * z0 + (-5/4 : ℝ) * z1 + (1/32 : ℝ) * z2 + (137/128 : ℝ) * z3 ≤ (1 : ℝ) →
  (5/4 : ℝ) * z0 + (-1/32 : ℝ) * z1 + (-137/128 : ℝ) * z2 + (35/128 : ℝ) * z3 ≤ (1 : ℝ) →
  (1 : ℝ) * z0 + (1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z3 ≤ (176119/42525 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 z2 z3 h0 h1 h2 h3
  linear_combination (17212/14175 : ℝ) * h0 + (1936/1701 : ℝ) * h1 + (3373/2835 : ℝ) * h2 + (944/1575 : ℝ) * h3

def claim2 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (5/4 : ℝ) * z0 + (-33/32 : ℝ) * z1 + (-141/128 : ℝ) * z2 + (-15/64 : ℝ) * z3 ≤ (1 : ℝ) →
  (33/32 : ℝ) * z0 + (141/128 : ℝ) * z1 + (15/64 : ℝ) * z2 + (-1299/2048 : ℝ) * z3 ≤ (1 : ℝ) →
  (-5/4 : ℝ) * z0 + (1/32 : ℝ) * z1 + (137/128 : ℝ) * z2 + (-35/128 : ℝ) * z3 ≤ (1 : ℝ) →
  (-1/32 : ℝ) * z0 + (-137/128 : ℝ) * z1 + (35/128 : ℝ) * z2 + (703/2048 : ℝ) * z3 ≤ (1 : ℝ) →
  (1 : ℝ) * z0 + (1 : ℝ) * z1 + (1 : ℝ) * z2 + (-1 : ℝ) * z3 ≤ (2684/945 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 z1 z2 z3 h0 h1 h2 h3
  linear_combination (698/4725 : ℝ) * h0 + (7312/4725 : ℝ) * h1 + (8662/14175 : ℝ) * h2 + (7568/14175 : ℝ) * h3

def claim3 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-5/4 : ℝ) * z0 + (33/32 : ℝ) * z1 + (141/128 : ℝ) * z2 + (15/64 : ℝ) * z3 ≤ (1 : ℝ) →
  (-33/32 : ℝ) * z0 + (-141/128 : ℝ) * z1 + (-15/64 : ℝ) * z2 + (1299/2048 : ℝ) * z3 ≤ (1 : ℝ) →
  (1/2 : ℝ) * z0 + (-5/4 : ℝ) * z1 + (1/32 : ℝ) * z2 + (137/128 : ℝ) * z3 ≤ (1 : ℝ) →
  (5/4 : ℝ) * z0 + (-1/32 : ℝ) * z1 + (-137/128 : ℝ) * z2 + (35/128 : ℝ) * z3 ≤ (1 : ℝ) →
  (1 : ℝ) * z0 + (1 : ℝ) * z1 + (-1 : ℝ) * z2 + (1 : ℝ) * z3 ≤ (50669/14175 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro z0 z1 z2 z3 h0 h1 h2 h3
  linear_combination (5812/4725 : ℝ) * h0 + (2384/14175 : ℝ) * h1 + (59/4725 : ℝ) * h2 + (1136/525 : ℝ) * h3

def claim4 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (5/4 : ℝ) * z0 + (-33/32 : ℝ) * z1 + (-141/128 : ℝ) * z2 + (-15/64 : ℝ) * z3 ≤ (1 : ℝ) →
  (141/128 : ℝ) * z0 + (15/64 : ℝ) * z1 + (-1299/2048 : ℝ) * z2 + (-4083/8192 : ℝ) * z3 ≤ (1 : ℝ) →
  (-1/2 : ℝ) * z0 + (5/4 : ℝ) * z1 + (-1/32 : ℝ) * z2 + (-137/128 : ℝ) * z3 ≤ (1 : ℝ) →
  (5/4 : ℝ) * z0 + (-1/32 : ℝ) * z1 + (-137/128 : ℝ) * z2 + (35/128 : ℝ) * z3 ≤ (1 : ℝ) →
  (1 : ℝ) * z0 + (1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z3 ≤ (244204/127575 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro z0 z1 z2 z3 h0 h1 h2 h3
  linear_combination (862/14175 : ℝ) * h0 + (82048/127575 : ℝ) * h1 + (10508/14175 : ℝ) * h2 + (19942/42525 : ℝ) * h3

def claim5 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-5/4 : ℝ) * z0 + (33/32 : ℝ) * z1 + (141/128 : ℝ) * z2 + (15/64 : ℝ) * z3 ≤ (1 : ℝ) →
  (33/32 : ℝ) * z0 + (141/128 : ℝ) * z1 + (15/64 : ℝ) * z2 + (-1299/2048 : ℝ) * z3 ≤ (1 : ℝ) →
  (1/2 : ℝ) * z0 + (-5/4 : ℝ) * z1 + (1/32 : ℝ) * z2 + (137/128 : ℝ) * z3 ≤ (1 : ℝ) →
  (-5/4 : ℝ) * z0 + (1/32 : ℝ) * z1 + (137/128 : ℝ) * z2 + (-35/128 : ℝ) * z3 ≤ (1 : ℝ) →
  (1 : ℝ) * z0 + (-1 : ℝ) * z1 + (1 : ℝ) * z2 + (1 : ℝ) * z3 ≤ (141259/42525 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  intro z0 z1 z2 z3 h0 h1 h2 h3
  linear_combination (4/567 : ℝ) * h0 + (41296/42525 : ℝ) * h1 + (23789/14175 : ℝ) * h2 + (1048/1575 : ℝ) * h3

def claim6 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (5/4 : ℝ) * z0 + (-33/32 : ℝ) * z1 + (-141/128 : ℝ) * z2 + (-15/64 : ℝ) * z3 ≤ (1 : ℝ) →
  (33/32 : ℝ) * z0 + (141/128 : ℝ) * z1 + (15/64 : ℝ) * z2 + (-1299/2048 : ℝ) * z3 ≤ (1 : ℝ) →
  (-5/4 : ℝ) * z0 + (1/32 : ℝ) * z1 + (137/128 : ℝ) * z2 + (-35/128 : ℝ) * z3 ≤ (1 : ℝ) →
  (-1/32 : ℝ) * z0 + (-137/128 : ℝ) * z1 + (35/128 : ℝ) * z2 + (703/2048 : ℝ) * z3 ≤ (1 : ℝ) →
  (1 : ℝ) * z0 + (-1 : ℝ) * z1 + (1 : ℝ) * z2 + (-1 : ℝ) * z3 ≤ (72932/14175 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  intro z0 z1 z2 z3 h0 h1 h2 h3
  linear_combination (2918/2835 : ℝ) * h0 + (19568/14175 : ℝ) * h1 + (11338/8505 : ℝ) * h2 + (59632/42525 : ℝ) * h3

def claim7 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-5/4 : ℝ) * z0 + (33/32 : ℝ) * z1 + (141/128 : ℝ) * z2 + (15/64 : ℝ) * z3 ≤ (1 : ℝ) →
  (-33/32 : ℝ) * z0 + (-141/128 : ℝ) * z1 + (-15/64 : ℝ) * z2 + (1299/2048 : ℝ) * z3 ≤ (1 : ℝ) →
  (1/2 : ℝ) * z0 + (-5/4 : ℝ) * z1 + (1/32 : ℝ) * z2 + (137/128 : ℝ) * z3 ≤ (1 : ℝ) →
  (5/4 : ℝ) * z0 + (-1/32 : ℝ) * z1 + (-137/128 : ℝ) * z2 + (35/128 : ℝ) * z3 ≤ (1 : ℝ) →
  (1 : ℝ) * z0 + (-1 : ℝ) * z1 + (-1 : ℝ) * z2 + (1 : ℝ) * z3 ≤ (923/525 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  intro z0 z1 z2 z3 h0 h1 h2 h3
  linear_combination (4/175 : ℝ) * h0 + (176/525 : ℝ) * h1 + (263/525 : ℝ) * h2 + (472/525 : ℝ) * h3

def claim8 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (5/4 : ℝ) * z0 + (-33/32 : ℝ) * z1 + (-141/128 : ℝ) * z2 + (-15/64 : ℝ) * z3 ≤ (1 : ℝ) →
  (33/32 : ℝ) * z0 + (141/128 : ℝ) * z1 + (15/64 : ℝ) * z2 + (-1299/2048 : ℝ) * z3 ≤ (1 : ℝ) →
  (-1/2 : ℝ) * z0 + (5/4 : ℝ) * z1 + (-1/32 : ℝ) * z2 + (-137/128 : ℝ) * z3 ≤ (1 : ℝ) →
  (-5/4 : ℝ) * z0 + (1/32 : ℝ) * z1 + (137/128 : ℝ) * z2 + (-35/128 : ℝ) * z3 ≤ (1 : ℝ) →
  (1 : ℝ) * z0 + (-1 : ℝ) * z1 + (-1 : ℝ) * z2 + (-1 : ℝ) * z3 ≤ (22513/8505 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  intro z0 z1 z2 z3 h0 h1 h2 h3
  linear_combination (4364/2835 : ℝ) * h0 + (3152/42525 : ℝ) * h1 + (5507/14175 : ℝ) * h2 + (1016/1575 : ℝ) * h3

def claim9 : Prop :=
  |((3/8 : ℝ) * (31500/9007 : ℝ) + (3/8 : ℝ) * (-22493/45035 : ℝ) + (-9/16 : ℝ) * (-90028/405315 : ℝ)) - (5/4 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num [abs_le]

def claim10 : Prop :=
  |((-9/32 : ℝ) * (31500/9007 : ℝ) + (-3/32 : ℝ) * (-22493/45035 : ℝ) + (-27/128 : ℝ) * (-90028/405315 : ℝ) + (-27/128 : ℝ) * (53972/81063 : ℝ)) - (-33/32 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num [abs_le]

def claim11 : Prop :=
  |((-45/128 : ℝ) * (31500/9007 : ℝ) + (-33/128 : ℝ) * (-22493/45035 : ℝ) + (81/512 : ℝ) * (-90028/405315 : ℝ) + (27/512 : ℝ) * (53972/81063 : ℝ)) - (-141/128 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num [abs_le]

def claim12 : Prop :=
  |((-9/128 : ℝ) * (31500/9007 : ℝ) + (21/256 : ℝ) * (-22493/45035 : ℝ) + (405/2048 : ℝ) * (-90028/405315 : ℝ) + (297/2048 : ℝ) * (53972/81063 : ℝ)) - (-15/64 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num [abs_le]

def claim13 : Prop :=
  |((207/1024 : ℝ) * (31500/9007 : ℝ) + (69/1024 : ℝ) * (-22493/45035 : ℝ) + (81/2048 : ℝ) * (-90028/405315 : ℝ) + (-189/4096 : ℝ) * (53972/81063 : ℝ)) - (1299/2048 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num [abs_le]

def claim14 : Prop :=
  |((9/64 : ℝ) * (31500/9007 : ℝ) + (-51/4096 : ℝ) * (-22493/45035 : ℝ) + (-1863/16384 : ℝ) * (-90028/405315 : ℝ) + (-621/16384 : ℝ) * (53972/81063 : ℝ)) - (4083/8192 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num [abs_le]

def claim15 : Prop :=
  |((-2151/32768 : ℝ) * (31500/9007 : ℝ) + (741/32768 : ℝ) * (-22493/45035 : ℝ) + (-81/1024 : ℝ) * (-90028/405315 : ℝ) + (459/65536 : ℝ) * (53972/81063 : ℝ)) - (-3585/16384 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  norm_num [abs_le]

def claim16 : Prop :=
  |((-12483/131072 : ℝ) * (31500/9007 : ℝ) + (-4161/131072 : ℝ) * (-22493/45035 : ℝ) + (19359/524288 : ℝ) * (-90028/405315 : ℝ) + (-6669/524288 : ℝ) * (53972/81063 : ℝ)) - (-43797/131072 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num [abs_le]

def claim17 : Prop :=
  |((1 : ℝ) * (-22493/45035 : ℝ)) - (-1/2 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num [abs_le]

def claim18 : Prop :=
  |((3/8 : ℝ) * (31500/9007 : ℝ) + (-5/8 : ℝ) * (-22493/45035 : ℝ) + (-9/16 : ℝ) * (53972/81063 : ℝ)) - (5/4 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  norm_num [abs_le]

def claim19 : Prop :=
  |((-3/32 : ℝ) * (31500/9007 : ℝ) + (-1/32 : ℝ) * (-22493/45035 : ℝ) + (-27/128 : ℝ) * (-90028/405315 : ℝ) + (45/128 : ℝ) * (53972/81063 : ℝ)) - (-1/32 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num [abs_le]

def claim20 : Prop :=
  |((-33/128 : ℝ) * (31500/9007 : ℝ) + (43/128 : ℝ) * (-22493/45035 : ℝ) + (27/512 : ℝ) * (-90028/405315 : ℝ) + (9/512 : ℝ) * (53972/81063 : ℝ)) - (-137/128 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num [abs_le]

def claim21 : Prop :=
  |((21/256 : ℝ) * (31500/9007 : ℝ) + (-37/128 : ℝ) * (-22493/45035 : ℝ) + (297/2048 : ℝ) * (-90028/405315 : ℝ) + (-387/2048 : ℝ) * (53972/81063 : ℝ)) - (35/128 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num [abs_le]

def claim22 : Prop :=
  |((69/1024 : ℝ) * (31500/9007 : ℝ) + (23/1024 : ℝ) * (-22493/45035 : ℝ) + (-189/4096 : ℝ) * (-90028/405315 : ℝ) + (333/2048 : ℝ) * (53972/81063 : ℝ)) - (703/2048 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  norm_num [abs_le]

def claim23 : Prop :=
  |((-51/4096 : ℝ) * (31500/9007 : ℝ) + (89/512 : ℝ) * (-22493/45035 : ℝ) + (-621/16384 : ℝ) * (-90028/405315 : ℝ) + (-207/16384 : ℝ) * (53972/81063 : ℝ)) - (-1069/8192 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num [abs_le]

def claim24 : Prop :=
  |((741/32768 : ℝ) * (31500/9007 : ℝ) + (-4127/32768 : ℝ) * (-22493/45035 : ℝ) + (459/65536 : ℝ) * (-90028/405315 : ℝ) + (-801/8192 : ℝ) * (53972/81063 : ℝ)) - (1235/16384 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  norm_num [abs_le]

def claim25 : Prop :=
  |((1 : ℝ) * (31500/9007 : ℝ)) - (0 : ℝ)| ≤ (4 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  norm_num [abs_le]

def claim26 : Prop :=
  |((1 : ℝ) * (-22493/45035 : ℝ)) - (0 : ℝ)| ≤ (4 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  norm_num [abs_le]

def claim27 : Prop :=
  |((1 : ℝ) * (-90028/405315 : ℝ)) - (0 : ℝ)| ≤ (4 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  norm_num [abs_le]

def claim28 : Prop :=
  |((1 : ℝ) * (53972/81063 : ℝ)) - (0 : ℝ)| ≤ (4 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  norm_num [abs_le]

def claim29 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-1/2 : ℝ) * z0 + (9/16 : ℝ) * z2 ≤ (-31223587499/25000000000 : ℝ) →
  (-5/16 : ℝ) * z0 + (-9/32 : ℝ) * z2 ≤ (-25754289841024999/25000000000000000 : ℝ) →
  (7/16 : ℝ) * z0 + (-45/256 : ℝ) * z2 ≤ (27566694585614847787501/25000000000000000000000 : ℝ) →
  (0 : ℝ) ≤ (-2873718303085151712499/25000000000000000000000 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  intro z0 z1 z2 z3 h0 h1 h2
  linear_combination (9/16 : ℝ) * h0 + (1/2 : ℝ) * h1 + (1 : ℝ) * h2

def claim30 : Prop :=
  (-2873718303085151712499/25000000000000000000000 : ℝ) < 0

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  |((3/2 : ℝ) * (135000/135031 : ℝ) + (3/4 : ℝ) * (-135007/270062 : ℝ) + (-27/16 : ℝ) * (-32/1215279 : ℝ) + (9/16 : ℝ) * (270026/1215279 : ℝ)) - (5/4 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check31 : claim31 := by
  unfold claim31
  norm_num [abs_le]

def claim32 : Prop :=
  |((-15/16 : ℝ) * (135000/135031 : ℝ) + (-27/32 : ℝ) * (-32/1215279 : ℝ) + (-27/64 : ℝ) * (270026/1215279 : ℝ)) - (-33/32 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  norm_num [abs_le]

def claim33 : Prop :=
  |((-21/16 : ℝ) * (135000/135031 : ℝ) + (-27/64 : ℝ) * (-135007/270062 : ℝ) + (135/256 : ℝ) * (-32/1215279 : ℝ)) - (-141/128 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check33 : claim33 := by
  unfold claim33
  norm_num [abs_le]

def claim34 : Prop :=
  |((-33/256 : ℝ) * (135000/135031 : ℝ) + (81/256 : ℝ) * (-135007/270062 : ℝ) + (189/256 : ℝ) * (-32/1215279 : ℝ) + (243/1024 : ℝ) * (270026/1215279 : ℝ)) - (-15/64 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  norm_num [abs_le]

def claim35 : Prop :=
  |((345/512 : ℝ) * (135000/135031 : ℝ) + (297/4096 : ℝ) * (-32/1215279 : ℝ) + (-729/4096 : ℝ) * (270026/1215279 : ℝ)) - (1299/2048 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check35 : claim35 := by
  unfold claim35
  norm_num [abs_le]

def claim36 : Prop :=
  |((1677/4096 : ℝ) * (135000/135031 : ℝ) + (-729/4096 : ℝ) * (-135007/270062 : ℝ) + (-3105/8192 : ℝ) * (-32/1215279 : ℝ)) - (4083/8192 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  norm_num [abs_le]

def claim37 : Prop :=
  |((-357/2048 : ℝ) * (135000/135031 : ℝ) + (2187/16384 : ℝ) * (-135007/270062 : ℝ) + (-15093/65536 : ℝ) * (-32/1215279 : ℝ) + (6561/65536 : ℝ) * (270026/1215279 : ℝ)) - (-3585/16384 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check37 : claim37 := by
  unfold claim37
  norm_num [abs_le]

def claim38 : Prop :=
  |((-20805/65536 : ℝ) * (135000/135031 : ℝ) + (3213/32768 : ℝ) * (-32/1215279 : ℝ) + (-19683/262144 : ℝ) * (270026/1215279 : ℝ)) - (-43797/131072 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check38 : claim38 := by
  unfold claim38
  norm_num [abs_le]

def claim39 : Prop :=
  |((1 : ℝ) * (135000/135031 : ℝ) + (3 : ℝ) * (-135007/270062 : ℝ)) - (-1/2 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check39 : claim39 := by
  unfold claim39
  norm_num [abs_le]

def claim40 : Prop :=
  |((1/2 : ℝ) * (135000/135031 : ℝ) + (-9/4 : ℝ) * (-135007/270062 : ℝ) + (-9/16 : ℝ) * (-32/1215279 : ℝ) + (-27/16 : ℝ) * (270026/1215279 : ℝ)) - (5/4 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check40 : claim40 := by
  unfold claim40
  norm_num [abs_le]

def claim41 : Prop :=
  |((-5/16 : ℝ) * (135000/135031 : ℝ) + (-9/32 : ℝ) * (-32/1215279 : ℝ) + (81/64 : ℝ) * (270026/1215279 : ℝ)) - (-1/32 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check41 : claim41 := by
  unfold claim41
  norm_num [abs_le]

def claim42 : Prop :=
  |((-7/16 : ℝ) * (135000/135031 : ℝ) + (81/64 : ℝ) * (-135007/270062 : ℝ) + (45/256 : ℝ) * (-32/1215279 : ℝ)) - (-137/128 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check42 : claim42 := by
  unfold claim42
  norm_num [abs_le]

def claim43 : Prop :=
  |((-11/256 : ℝ) * (135000/135031 : ℝ) + (-243/256 : ℝ) * (-135007/270062 : ℝ) + (63/256 : ℝ) * (-32/1215279 : ℝ) + (-729/1024 : ℝ) * (270026/1215279 : ℝ)) - (35/128 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check43 : claim43 := by
  unfold claim43
  norm_num [abs_le]

def claim44 : Prop :=
  |((115/512 : ℝ) * (135000/135031 : ℝ) + (99/4096 : ℝ) * (-32/1215279 : ℝ) + (2187/4096 : ℝ) * (270026/1215279 : ℝ)) - (703/2048 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check44 : claim44 := by
  unfold claim44
  norm_num [abs_le]

def claim45 : Prop :=
  |((559/4096 : ℝ) * (135000/135031 : ℝ) + (2187/4096 : ℝ) * (-135007/270062 : ℝ) + (-1035/8192 : ℝ) * (-32/1215279 : ℝ)) - (-1069/8192 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check45 : claim45 := by
  unfold claim45
  norm_num [abs_le]

def claim46 : Prop :=
  |((-119/2048 : ℝ) * (135000/135031 : ℝ) + (-6561/16384 : ℝ) * (-135007/270062 : ℝ) + (-5031/65536 : ℝ) * (-32/1215279 : ℝ) + (-19683/65536 : ℝ) * (270026/1215279 : ℝ)) - (1235/16384 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check46 : claim46 := by
  unfold claim46
  norm_num [abs_le]

def claim47 : Prop :=
  |((1 : ℝ) * (135000/135031 : ℝ)) - (0 : ℝ)| ≤ (4 : ℝ)

private theorem check47 : claim47 := by
  unfold claim47
  norm_num [abs_le]

def claim48 : Prop :=
  |((1 : ℝ) * (-135007/270062 : ℝ)) - (0 : ℝ)| ≤ (4 : ℝ)

private theorem check48 : claim48 := by
  unfold claim48
  norm_num [abs_le]

def claim49 : Prop :=
  |((1 : ℝ) * (-32/1215279 : ℝ)) - (0 : ℝ)| ≤ (4 : ℝ)

private theorem check49 : claim49 := by
  unfold claim49
  norm_num [abs_le]

def claim50 : Prop :=
  |((1 : ℝ) * (270026/1215279 : ℝ)) - (0 : ℝ)| ≤ (4 : ℝ)

private theorem check50 : claim50 := by
  unfold claim50
  norm_num [abs_le]

def claim51 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (3/8 : ℝ) * z0 + (3/8 : ℝ) * z1 + (-9/16 : ℝ) * z2 ≤ (31276412501/25000000000 : ℝ) →
  (-27/64 : ℝ) * z0 + (-3/32 : ℝ) * z1 + (-27/128 : ℝ) * z2 + (-27/128 : ℝ) * z3 ≤ (-25754264841024999/25000000000000000 : ℝ) →
  (-189/512 : ℝ) * z0 + (-159/512 : ℝ) * z1 + (243/1024 : ℝ) * z2 + (27/512 : ℝ) * z3 ≤ (-27511363226860152212499/25000000000000000000000 : ℝ) →
  (405/4096 : ℝ) * z0 + (111/1024 : ℝ) * z1 + (1701/8192 : ℝ) * z2 + (1431/8192 : ℝ) * z3 ≤ (-5830735228648426639057149999/25000000000000000000000000000 : ℝ) →
  (8019/32768 : ℝ) * z0 + (4719/32768 : ℝ) * z1 + (-3645/65536 : ℝ) * z2 + (-999/16384 : ℝ) * z3 ≤ (15886769757249648887810851569162501/25000000000000000000000000000000000 : ℝ) →
  (0 : ℝ) ≤ (-3798863024209390070585357805587499/25000000000000000000000000000000000 : ℝ)

private theorem check51 : claim51 := by
  unfold claim51
  intro z0 z1 z2 z3 h0 h1 h2 h3 h4
  linear_combination (81/256 : ℝ) * h0 + (9/64 : ℝ) * h1 + (57/64 : ℝ) * h2 + (1/4 : ℝ) * h3 + (1 : ℝ) * h4

def claim52 : Prop :=
  (-3798863024209390070585357805587499/25000000000000000000000000000000000 : ℝ) < 0

private theorem check52 : claim52 := by
  unfold claim52
  norm_num

def claim53 : Prop :=
  |((-3/4 : ℝ) * (244867171/70037746 : ℝ) + (3/8 : ℝ) * (349920000/35018873 : ℝ) + (-9/16 : ℝ) * (-69792646/315169857 : ℝ)) - (5/4 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check53 : claim53 := by
  unfold claim53
  norm_num [abs_le]

def claim54 : Prop :=
  |((9/64 : ℝ) * (244867171/70037746 : ℝ) + (3/64 : ℝ) * (-105114199/210113238 : ℝ) + (-9/64 : ℝ) * (349920000/35018873 : ℝ) + (27/64 : ℝ) * (-69792646/315169857 : ℝ) + (-27/128 : ℝ) * (1066340/945509571 : ℝ)) - (-33/32 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check54 : claim54 := by
  unfold claim54
  norm_num [abs_le]

def claim55 : Prop :=
  |((135/512 : ℝ) * (244867171/70037746 : ℝ) + (-27/512 : ℝ) * (-105114199/210113238 : ℝ) + (-105/512 : ℝ) * (349920000/35018873 : ℝ) + (-81/1024 : ℝ) * (-69792646/315169857 : ℝ) + (-27/1024 : ℝ) * (210040858/315169857 : ℝ) + (81/1024 : ℝ) * (1066340/945509571 : ℝ)) - (-141/128 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check55 : claim55 := by
  unfold claim55
  norm_num [abs_le]

def claim56 : Prop :=
  |((-1449/4096 : ℝ) * (244867171/70037746 : ℝ) + (-51/4096 : ℝ) * (-105114199/210113238 : ℝ) + (387/4096 : ℝ) * (349920000/35018873 : ℝ) + (-1215/8192 : ℝ) * (-69792646/315169857 : ℝ) + (243/8192 : ℝ) * (210040858/315169857 : ℝ) + (945/8192 : ℝ) * (1066340/945509571 : ℝ)) - (-15/64 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check56 : claim56 := by
  unfold claim56
  norm_num [abs_le]

def claim57 : Prop :=
  |((4995/32768 : ℝ) * (244867171/70037746 : ℝ) + (1665/32768 : ℝ) * (-105114199/210113238 : ℝ) + (543/32768 : ℝ) * (349920000/35018873 : ℝ) + (13041/65536 : ℝ) * (-69792646/315169857 : ℝ) + (459/65536 : ℝ) * (210040858/315169857 : ℝ) + (-3483/65536 : ℝ) * (1066340/945509571 : ℝ)) - (1299/2048 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check57 : claim57 := by
  unfold claim57
  norm_num [abs_le]

def claim58 : Prop :=
  |((23823/262144 : ℝ) * (244867171/70037746 : ℝ) + (-7611/262144 : ℝ) * (-105114199/210113238 : ℝ) + (4347/262144 : ℝ) * (349920000/35018873 : ℝ) + (-44955/524288 : ℝ) * (-69792646/315169857 : ℝ) + (-14985/524288 : ℝ) * (210040858/315169857 : ℝ) + (-4887/524288 : ℝ) * (1066340/945509571 : ℝ)) - (4083/8192 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check58 : claim58 := by
  unfold claim58
  norm_num [abs_le]

def claim59 : Prop :=
  |((-309717/2097152 : ℝ) * (244867171/70037746 : ℝ) + (-9927/2097152 : ℝ) * (-105114199/210113238 : ℝ) + (57351/2097152 : ℝ) * (349920000/35018873 : ℝ) + (-214407/4194304 : ℝ) * (-69792646/315169857 : ℝ) + (68499/4194304 : ℝ) * (210040858/315169857 : ℝ) + (-39123/4194304 : ℝ) * (1066340/945509571 : ℝ)) - (-3585/16384 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check59 : claim59 := by
  unfold claim59
  norm_num [abs_le]

def claim60 : Prop :=
  |((1172727/16777216 : ℝ) * (244867171/70037746 : ℝ) + (390909/16777216 : ℝ) * (-105114199/210113238 : ℝ) + (-923517/16777216 : ℝ) * (349920000/35018873 : ℝ) + (2787453/33554432 : ℝ) * (-69792646/315169857 : ℝ) + (89343/33554432 : ℝ) * (210040858/315169857 : ℝ) + (-516159/33554432 : ℝ) * (1066340/945509571 : ℝ)) - (-43797/131072 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check60 : claim60 := by
  unfold claim60
  norm_num [abs_le]

def claim61 : Prop :=
  |((1 : ℝ) * (-105114199/210113238 : ℝ)) - (-1/2 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check61 : claim61 := by
  unfold claim61
  norm_num [abs_le]

def claim62 : Prop :=
  |((-3/4 : ℝ) * (-105114199/210113238 : ℝ) + (1/8 : ℝ) * (349920000/35018873 : ℝ) + (-9/16 : ℝ) * (210040858/315169857 : ℝ)) - (5/4 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check62 : claim62 := by
  unfold claim62
  norm_num [abs_le]

def claim63 : Prop :=
  |((3/64 : ℝ) * (244867171/70037746 : ℝ) + (1/64 : ℝ) * (-105114199/210113238 : ℝ) + (-3/64 : ℝ) * (349920000/35018873 : ℝ) + (27/64 : ℝ) * (210040858/315169857 : ℝ) + (-9/128 : ℝ) * (1066340/945509571 : ℝ)) - (-1/32 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check63 : claim63 := by
  unfold claim63
  norm_num [abs_le]

def claim64 : Prop :=
  |((-27/512 : ℝ) * (244867171/70037746 : ℝ) + (207/512 : ℝ) * (-105114199/210113238 : ℝ) + (-35/512 : ℝ) * (349920000/35018873 : ℝ) + (-27/1024 : ℝ) * (-69792646/315169857 : ℝ) + (-9/1024 : ℝ) * (210040858/315169857 : ℝ) + (27/1024 : ℝ) * (1066340/945509571 : ℝ)) - (-137/128 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check64 : claim64 := by
  unfold claim64
  norm_num [abs_le]

def claim65 : Prop :=
  |((-51/4096 : ℝ) * (244867171/70037746 : ℝ) + (-1313/4096 : ℝ) * (-105114199/210113238 : ℝ) + (129/4096 : ℝ) * (349920000/35018873 : ℝ) + (243/8192 : ℝ) * (-69792646/315169857 : ℝ) + (-1863/8192 : ℝ) * (210040858/315169857 : ℝ) + (315/8192 : ℝ) * (1066340/945509571 : ℝ)) - (35/128 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check65 : claim65 := by
  unfold claim65
  norm_num [abs_le]

def claim66 : Prop :=
  |((1665/32768 : ℝ) * (244867171/70037746 : ℝ) + (555/32768 : ℝ) * (-105114199/210113238 : ℝ) + (181/32768 : ℝ) * (349920000/35018873 : ℝ) + (459/65536 : ℝ) * (-69792646/315169857 : ℝ) + (11817/65536 : ℝ) * (210040858/315169857 : ℝ) + (-1161/65536 : ℝ) * (1066340/945509571 : ℝ)) - (703/2048 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check66 : claim66 := by
  unfold claim66
  norm_num [abs_le]

def claim67 : Prop :=
  |((-7611/262144 : ℝ) * (244867171/70037746 : ℝ) + (44119/262144 : ℝ) * (-105114199/210113238 : ℝ) + (1449/262144 : ℝ) * (349920000/35018873 : ℝ) + (-14985/524288 : ℝ) * (-69792646/315169857 : ℝ) + (-4995/524288 : ℝ) * (210040858/315169857 : ℝ) + (-1629/524288 : ℝ) * (1066340/945509571 : ℝ)) - (-1069/8192 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check67 : claim67 := by
  unfold claim67
  norm_num [abs_le]

def claim68 : Prop :=
  |((-9927/2097152 : ℝ) * (244867171/70037746 : ℝ) + (-283245/2097152 : ℝ) * (-105114199/210113238 : ℝ) + (19117/2097152 : ℝ) * (349920000/35018873 : ℝ) + (68499/4194304 : ℝ) * (-69792646/315169857 : ℝ) + (-397071/4194304 : ℝ) * (210040858/315169857 : ℝ) + (-13041/4194304 : ℝ) * (1066340/945509571 : ℝ)) - (1235/16384 : ℝ)| ≤ (1/1000 : ℝ)

private theorem check68 : claim68 := by
  unfold claim68
  norm_num [abs_le]

def claim69 : Prop :=
  |((1 : ℝ) * (244867171/70037746 : ℝ)) - (0 : ℝ)| ≤ (16 : ℝ)

private theorem check69 : claim69 := by
  unfold claim69
  norm_num [abs_le]

def claim70 : Prop :=
  |((1 : ℝ) * (-105114199/210113238 : ℝ)) - (0 : ℝ)| ≤ (16 : ℝ)

private theorem check70 : claim70 := by
  unfold claim70
  norm_num [abs_le]

def claim71 : Prop :=
  |((1 : ℝ) * (349920000/35018873 : ℝ)) - (0 : ℝ)| ≤ (16 : ℝ)

private theorem check71 : claim71 := by
  unfold claim71
  norm_num [abs_le]

def claim72 : Prop :=
  |((1 : ℝ) * (-69792646/315169857 : ℝ)) - (0 : ℝ)| ≤ (16 : ℝ)

private theorem check72 : claim72 := by
  unfold claim72
  norm_num [abs_le]

def claim73 : Prop :=
  |((1 : ℝ) * (210040858/315169857 : ℝ)) - (0 : ℝ)| ≤ (16 : ℝ)

private theorem check73 : claim73 := by
  unfold claim73
  norm_num [abs_le]

def claim74 : Prop :=
  |((1 : ℝ) * (1066340/945509571 : ℝ)) - (0 : ℝ)| ≤ (16 : ℝ)

private theorem check74 : claim74 := by
  unfold claim74
  norm_num [abs_le]

theorem constraints : ((((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ (claim7 ∧ claim8)))) ∧ (((claim9 ∧ claim10) ∧ (claim11 ∧ claim12)) ∧ ((claim13 ∧ claim14) ∧ (claim15 ∧ (claim16 ∧ claim17))))) ∧ ((((claim18 ∧ claim19) ∧ (claim20 ∧ claim21)) ∧ ((claim22 ∧ claim23) ∧ (claim24 ∧ (claim25 ∧ claim26)))) ∧ (((claim27 ∧ claim28) ∧ (claim29 ∧ (claim30 ∧ claim31))) ∧ ((claim32 ∧ claim33) ∧ (claim34 ∧ (claim35 ∧ claim36)))))) ∧ (((((claim37 ∧ claim38) ∧ (claim39 ∧ claim40)) ∧ ((claim41 ∧ claim42) ∧ (claim43 ∧ (claim44 ∧ claim45)))) ∧ (((claim46 ∧ claim47) ∧ (claim48 ∧ (claim49 ∧ claim50))) ∧ ((claim51 ∧ claim52) ∧ (claim53 ∧ (claim54 ∧ claim55))))) ∧ ((((claim56 ∧ claim57) ∧ (claim58 ∧ claim59)) ∧ ((claim60 ∧ claim61) ∧ (claim62 ∧ (claim63 ∧ claim64)))) ∧ (((claim65 ∧ claim66) ∧ (claim67 ∧ (claim68 ∧ claim69))) ∧ ((claim70 ∧ claim71) ∧ (claim72 ∧ (claim73 ∧ claim74))))))) :=
  ⟨⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, ⟨check7, check8⟩⟩⟩⟩, ⟨⟨⟨check9, check10⟩, ⟨check11, check12⟩⟩, ⟨⟨check13, check14⟩, ⟨check15, ⟨check16, check17⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check18, check19⟩, ⟨check20, check21⟩⟩, ⟨⟨check22, check23⟩, ⟨check24, ⟨check25, check26⟩⟩⟩⟩, ⟨⟨⟨check27, check28⟩, ⟨check29, ⟨check30, check31⟩⟩⟩, ⟨⟨check32, check33⟩, ⟨check34, ⟨check35, check36⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check37, check38⟩, ⟨check39, check40⟩⟩, ⟨⟨check41, check42⟩, ⟨check43, ⟨check44, check45⟩⟩⟩⟩, ⟨⟨⟨check46, check47⟩, ⟨check48, ⟨check49, check50⟩⟩⟩, ⟨⟨check51, check52⟩, ⟨check53, ⟨check54, check55⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check56, check57⟩, ⟨check58, check59⟩⟩, ⟨⟨check60, check61⟩, ⟨check62, ⟨check63, check64⟩⟩⟩⟩, ⟨⟨⟨check65, check66⟩, ⟨check67, ⟨check68, check69⟩⟩⟩, ⟨⟨check70, check71⟩, ⟨check72, ⟨check73, check74⟩⟩⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Passive.recurrence
#print axioms Passive.shift
#print axioms Passive.dependence
#print axioms Passive.residual
#print axioms Passive.cover
#print axioms Passive.floor
#print axioms Passive.lift
#print axioms Passive.transport
