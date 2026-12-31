-- Upper witnesses and sharpness apply only to the strict polynomial tests.
import PhysicsCAS.Ratio

noncomputable section
namespace Generated
set_option maxHeartbeats 13000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

def fRoot (x0 x1 x2 x3 : ℝ) :=
    (14869/6272 : ℝ) * x0^3 +
    (54387/6272 : ℝ) * x0^2 * x1 +
    (-765/56 : ℝ) * x0^2 * x2 +
    (7187/3136 : ℝ) * x0^2 * x3 +
    (2185/196 : ℝ) * x0 * x1^2 +
    (-27071/1568 : ℝ) * x0 * x1 * x2 +
    (46757/3136 : ℝ) * x0 * x1 * x3 +
    (6073/1568 : ℝ) * x0 * x2^2 +
    (439/32 : ℝ) * x0 * x2 * x3 +
    (18133/6272 : ℝ) * x0 * x3^2 +
    (801/224 : ℝ) * x1^3 +
    (4653/784 : ℝ) * x1^2 * x2 +
    (29107/1568 : ℝ) * x1^2 * x3 +
    (87359/1568 : ℝ) * x1 * x2^2 +
    (76067/1568 : ℝ) * x1 * x2 * x3 +
    (50663/6272 : ℝ) * x1 * x3^2 +
    (20131/392 : ℝ) * x2^3 +
    (4139/98 : ℝ) * x2^2 * x3 +
    (359/32 : ℝ) * x2 * x3^2 +
    (1521/1568 : ℝ) * x3^3

def gRoot (x0 x1 x2 x3 : ℝ) :=
    (-10219/6272 : ℝ) * x0^3 +
    (54387/6272 : ℝ) * x0^2 * x1 +
    (803/56 : ℝ) * x0^2 * x2 +
    (16595/3136 : ℝ) * x0^2 * x3 +
    (4537/196 : ℝ) * x0 * x1^2 +
    (16833/1568 : ℝ) * x0 * x1 * x2 +
    (56165/3136 : ℝ) * x0 * x1 * x3 +
    (-69191/1568 : ℝ) * x0 * x2^2 +
    (55/32 : ℝ) * x0 * x2 * x3 +
    (18133/6272 : ℝ) * x0 * x3^2 +
    (-991/224 : ℝ) * x1^3 +
    (-39251/784 : ℝ) * x1^2 * x2 +
    (19699/1568 : ℝ) * x1^2 * x3 +
    (-63169/1568 : ℝ) * x1 * x2^2 +
    (38435/1568 : ℝ) * x1 * x2 * x3 +
    (50663/6272 : ℝ) * x1 * x3^2 +
    (20131/392 : ℝ) * x2^3 +
    (4139/98 : ℝ) * x2^2 * x3 +
    (359/32 : ℝ) * x2 * x3^2 +
    (1521/1568 : ℝ) * x3^3

def fRootL (x0 x1 x2 x3 : ℝ) :=
    (14869/6272 : ℝ) * x0^3 +
    (54387/6272 : ℝ) * x0^2 * x1 +
    (23187/1568 : ℝ) * x0^2 * x2 +
    (7187/3136 : ℝ) * x0^2 * x3 +
    (2185/196 : ℝ) * x0 * x1^2 +
    (81703/1568 : ℝ) * x0 * x1 * x2 +
    (46757/3136 : ℝ) * x0 * x1 * x3 +
    (13141/1568 : ℝ) * x0 * x2^2 +
    (50259/1568 : ℝ) * x0 * x2 * x3 +
    (18133/6272 : ℝ) * x0 * x3^2 +
    (801/224 : ℝ) * x1^3 +
    (5659/112 : ℝ) * x1^2 * x2 +
    (29107/1568 : ℝ) * x1^2 * x3 +
    (28089/224 : ℝ) * x1 * x2^2 +
    (169581/1568 : ℝ) * x1 * x2 * x3 +
    (50663/6272 : ℝ) * x1 * x3^2 +
    (52441/392 : ℝ) * x2^2 * x3 +
    (8931/392 : ℝ) * x2 * x3^2 +
    (1521/1568 : ℝ) * x3^3

def gRootL (x0 x1 x2 x3 : ℝ) :=
    (-10219/6272 : ℝ) * x0^3 +
    (54387/6272 : ℝ) * x0^2 * x1 +
    (-8173/1568 : ℝ) * x0^2 * x2 +
    (16595/3136 : ℝ) * x0^2 * x3 +
    (4537/196 : ℝ) * x0 * x1^2 +
    (125607/1568 : ℝ) * x0 * x1 * x2 +
    (56165/3136 : ℝ) * x0 * x1 * x3 +
    (-11947/1568 : ℝ) * x0 * x2^2 +
    (69075/1568 : ℝ) * x0 * x2 * x3 +
    (18133/6272 : ℝ) * x0 * x3^2 +
    (-991/224 : ℝ) * x1^3 +
    (4763/112 : ℝ) * x1^2 * x2 +
    (19699/1568 : ℝ) * x1^2 * x3 +
    (31673/224 : ℝ) * x1 * x2^2 +
    (150765/1568 : ℝ) * x1 * x2 * x3 +
    (50663/6272 : ℝ) * x1 * x3^2 +
    (52441/392 : ℝ) * x2^2 * x3 +
    (8931/392 : ℝ) * x2 * x3^2 +
    (1521/1568 : ℝ) * x3^3

theorem checkRootL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootL x0 x1 x2 x3 ∨ 0 ≤ gRootL x0 x1 x2 x3 := by
  left
  unfold fRootL
  positivity

def fRootR (x0 x1 x2 x3 : ℝ) :=
    (28089/224 : ℝ) * x0^2 * x1 +
    (-13141/392 : ℝ) * x0^2 * x2 +
    (52441/392 : ℝ) * x0^2 * x3 +
    (5659/112 : ℝ) * x0 * x1^2 +
    (33217/784 : ℝ) * x0 * x1 * x2 +
    (169581/1568 : ℝ) * x0 * x1 * x3 +
    (33233/196 : ℝ) * x0 * x2^2 +
    (54623/392 : ℝ) * x0 * x2 * x3 +
    (8931/392 : ℝ) * x0 * x3^2 +
    (801/224 : ℝ) * x1^3 +
    (4653/784 : ℝ) * x1^2 * x2 +
    (29107/1568 : ℝ) * x1^2 * x3 +
    (87359/1568 : ℝ) * x1 * x2^2 +
    (76067/1568 : ℝ) * x1 * x2 * x3 +
    (50663/6272 : ℝ) * x1 * x3^2 +
    (20131/392 : ℝ) * x2^3 +
    (4139/98 : ℝ) * x2^2 * x3 +
    (359/32 : ℝ) * x2 * x3^2 +
    (1521/1568 : ℝ) * x3^3

def gRootR (x0 x1 x2 x3 : ℝ) :=
    (31673/224 : ℝ) * x0^2 * x1 +
    (11947/392 : ℝ) * x0^2 * x2 +
    (52441/392 : ℝ) * x0^2 * x3 +
    (4763/112 : ℝ) * x0 * x1^2 +
    (-29503/784 : ℝ) * x0 * x1 * x2 +
    (150765/1568 : ℝ) * x0 * x1 * x3 +
    (-4399/196 : ℝ) * x0 * x2^2 +
    (35807/392 : ℝ) * x0 * x2 * x3 +
    (8931/392 : ℝ) * x0 * x3^2 +
    (-991/224 : ℝ) * x1^3 +
    (-39251/784 : ℝ) * x1^2 * x2 +
    (19699/1568 : ℝ) * x1^2 * x3 +
    (-63169/1568 : ℝ) * x1 * x2^2 +
    (38435/1568 : ℝ) * x1 * x2 * x3 +
    (50663/6272 : ℝ) * x1 * x3^2 +
    (20131/392 : ℝ) * x2^3 +
    (4139/98 : ℝ) * x2^2 * x3 +
    (359/32 : ℝ) * x2 * x3^2 +
    (1521/1568 : ℝ) * x3^3

def fRootRL (x0 x1 x2 x3 : ℝ) :=
    (28089/224 : ℝ) * x0^2 * x1 +
    (144059/1568 : ℝ) * x0^2 * x2 +
    (52441/392 : ℝ) * x0^2 * x3 +
    (5659/112 : ℝ) * x0 * x1^2 +
    (112443/784 : ℝ) * x0 * x1 * x2 +
    (169581/1568 : ℝ) * x0 * x1 * x3 +
    (102881/392 : ℝ) * x0 * x2^2 +
    (55439/224 : ℝ) * x0 * x2 * x3 +
    (8931/392 : ℝ) * x0 * x3^2 +
    (801/224 : ℝ) * x1^3 +
    (26127/1568 : ℝ) * x1^2 * x2 +
    (29107/1568 : ℝ) * x1^2 * x3 +
    (15349/196 : ℝ) * x1 * x2^2 +
    (19183/224 : ℝ) * x1 * x2 * x3 +
    (50663/6272 : ℝ) * x1 * x3^2 +
    (45699/392 : ℝ) * x2^3 +
    (85699/784 : ℝ) * x2^2 * x3 +
    (121027/6272 : ℝ) * x2 * x3^2 +
    (1521/1568 : ℝ) * x3^3

def gRootRL (x0 x1 x2 x3 : ℝ) :=
    (31673/224 : ℝ) * x0^2 * x1 +
    (269499/1568 : ℝ) * x0^2 * x2 +
    (52441/392 : ℝ) * x0^2 * x3 +
    (4763/112 : ℝ) * x0 * x1^2 +
    (37179/784 : ℝ) * x0 * x1 * x2 +
    (150765/1568 : ℝ) * x0 * x1 * x3 +
    (-6879/392 : ℝ) * x0 * x2^2 +
    (41999/224 : ℝ) * x0 * x2 * x3 +
    (8931/392 : ℝ) * x0 * x3^2 +
    (-991/224 : ℝ) * x1^3 +
    (-99313/1568 : ℝ) * x1^2 * x2 +
    (19699/1568 : ℝ) * x1^2 * x3 +
    (-30123/196 : ℝ) * x1 * x2^2 +
    (11119/224 : ℝ) * x1 * x2 * x3 +
    (50663/6272 : ℝ) * x1 * x3^2 +
    (-17021/392 : ℝ) * x2^3 +
    (62179/784 : ℝ) * x2^2 * x3 +
    (121027/6272 : ℝ) * x2 * x3^2 +
    (1521/1568 : ℝ) * x3^3

theorem checkRootRL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootRL x0 x1 x2 x3 ∨ 0 ≤ gRootRL x0 x1 x2 x3 := by
  left
  unfold fRootRL
  positivity

def fRootRR (x0 x1 x2 x3 : ℝ) :=
    (144059/1568 : ℝ) * x0^2 * x1 +
    (-13141/392 : ℝ) * x0^2 * x2 +
    (52441/392 : ℝ) * x0^2 * x3 +
    (102881/392 : ℝ) * x0 * x1^2 +
    (299081/784 : ℝ) * x0 * x1 * x2 +
    (55439/224 : ℝ) * x0 * x1 * x3 +
    (33233/196 : ℝ) * x0 * x2^2 +
    (54623/392 : ℝ) * x0 * x2 * x3 +
    (8931/392 : ℝ) * x0 * x3^2 +
    (45699/392 : ℝ) * x1^3 +
    (106399/392 : ℝ) * x1^2 * x2 +
    (85699/784 : ℝ) * x1^2 * x3 +
    (328931/1568 : ℝ) * x1 * x2^2 +
    (208515/1568 : ℝ) * x1 * x2 * x3 +
    (121027/6272 : ℝ) * x1 * x3^2 +
    (20131/392 : ℝ) * x2^3 +
    (4139/98 : ℝ) * x2^2 * x3 +
    (359/32 : ℝ) * x2 * x3^2 +
    (1521/1568 : ℝ) * x3^3

def gRootRR (x0 x1 x2 x3 : ℝ) :=
    (269499/1568 : ℝ) * x0^2 * x1 +
    (11947/392 : ℝ) * x0^2 * x2 +
    (52441/392 : ℝ) * x0^2 * x3 +
    (-6879/392 : ℝ) * x0 * x1^2 +
    (-64695/784 : ℝ) * x0 * x1 * x2 +
    (41999/224 : ℝ) * x0 * x1 * x3 +
    (-4399/196 : ℝ) * x0 * x2^2 +
    (35807/392 : ℝ) * x0 * x2 * x3 +
    (8931/392 : ℝ) * x0 * x3^2 +
    (-17021/392 : ℝ) * x1^3 +
    (9183/392 : ℝ) * x1^2 * x2 +
    (62179/784 : ℝ) * x1^2 * x3 +
    (178403/1568 : ℝ) * x1 * x2^2 +
    (170883/1568 : ℝ) * x1 * x2 * x3 +
    (121027/6272 : ℝ) * x1 * x3^2 +
    (20131/392 : ℝ) * x2^3 +
    (4139/98 : ℝ) * x2^2 * x3 +
    (359/32 : ℝ) * x2 * x3^2 +
    (1521/1568 : ℝ) * x3^3

theorem checkRootRR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootRR x0 x1 x2 x3 ∨ 0 ≤ gRootRR x0 x1 x2 x3 := by
  have pos : 0 ≤ (1/3 : ℝ)*fRootRR x0 x1 x2 x3+(2/3 : ℝ)*gRootRR x0 x1 x2 x3 := by
    rw [show (1/3 : ℝ)*fRootRR x0 x1 x2 x3+(2/3 : ℝ)*gRootRR x0 x1 x2 x3 = (683057/4704 : ℝ) * x0^2 * x1 +
    (10753/1176 : ℝ) * x0^2 * x2 +
    (52441/392 : ℝ) * x0^2 * x3 +
    (89123/1176 : ℝ) * x0 * x1^2 +
    (169691/2352 : ℝ) * x0 * x1 * x2 +
    (46479/224 : ℝ) * x0 * x1 * x3 +
    (8145/196 : ℝ) * x0 * x2^2 +
    (42079/392 : ℝ) * x0 * x2 * x3 +
    (8931/392 : ℝ) * x0 * x3^2 +
    (11657/1176 : ℝ) * x1^3 +
    (124765/1176 : ℝ) * x1^2 * x2 +
    (70019/784 : ℝ) * x1^2 * x3 +
    (228579/1568 : ℝ) * x1 * x2^2 +
    (183427/1568 : ℝ) * x1 * x2 * x3 +
    (121027/6272 : ℝ) * x1 * x3^2 +
    (20131/392 : ℝ) * x2^3 +
    (4139/98 : ℝ) * x2^2 * x3 +
    (359/32 : ℝ) * x2 * x3^2 +
    (1521/1568 : ℝ) * x3^3 by
      unfold fRootRR gRootRR
      ring]
    positivity
  by_contra! bad
  linarith

theorem checkRootR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootR x0 x1 x2 x3 ∨ 0 ≤ gRootR x0 x1 x2 x3 := by
  rcases le_total (1*x2) (1*x1) with cut | cut
  · have feq : fRootR x0 x1 x2 x3 = fRootRL x0 (x1-1*(x2/1)) (x2/1) x3 := by
      unfold fRootR fRootRL
      ring
    have geq : gRootR x0 x1 x2 x3 = gRootRL x0 (x1-1*(x2/1)) (x2/1) x3 := by
      unfold gRootR gRootRL
      ring
    rw [feq, geq]
    apply checkRootRL <;> linarith
  · have feq : fRootR x0 x1 x2 x3 = fRootRR x0 (x1/1) (x2-1*(x1/1)) x3 := by
      unfold fRootR fRootRR
      ring
    have geq : gRootR x0 x1 x2 x3 = gRootRR x0 (x1/1) (x2-1*(x1/1)) x3 := by
      unfold gRootR gRootRR
      ring
    rw [feq, geq]
    apply checkRootRR <;> linarith

theorem checkRoot (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRoot x0 x1 x2 x3 ∨ 0 ≤ gRoot x0 x1 x2 x3 := by
  rcases le_total (4*x2) (1*x0) with cut | cut
  · have feq : fRoot x0 x1 x2 x3 = fRootL (x0-4*(x2/1)) x1 (x2/1) x3 := by
      unfold fRoot fRootL
      ring
    have geq : gRoot x0 x1 x2 x3 = gRootL (x0-4*(x2/1)) x1 (x2/1) x3 := by
      unfold gRoot gRootL
      ring
    rw [feq, geq]
    apply checkRootL <;> linarith
  · have feq : fRoot x0 x1 x2 x3 = fRootR (x0/4) x1 (x2-1*(x0/4)) x3 := by
      unfold fRoot fRootR
      ring
    have geq : gRoot x0 x1 x2 x3 = gRootR (x0/4) x1 (x2-1*(x0/4)) x3 := by
      unfold gRoot gRootR
      ring
    rw [feq, geq]
    apply checkRootR <;> linarith

theorem lower : Ratio.Holds (104 : ℝ) := by
  intro x0 x1 x2 e h0 h1 h2 he hf hg
  by_contra! bad
  let r := (104 : ℝ)*e-((48 : ℝ)*e+((1 : ℝ)*x0 + (2 : ℝ)*x1 + (2 : ℝ)*x2))
  have hr : 0 ≤ r := by unfold r; linarith
  have ok := checkRoot x0 x1 x2 r h0 h1 h2 hr
  have feq : fRoot x0 x1 x2 r = PlaneLimit.cubic x0 x1 x2 e := by
    unfold fRoot r PlaneLimit.cubic
    ring
  have geq : gRoot x0 x1 x2 r = Ratio.secondCost x0 x1 x2 e := by
    unfold gRoot r Ratio.secondCost
    unfold PlaneLimit.cubic
    ring
  rw [feq,geq] at ok
  exact ok.elim (not_le.mpr hf) (not_le.mpr hg)

theorem physical : ∀ (v : ScaleOrbit.Point) (a c : ℝ), LeadingFields.Periods v →
    0 ≤ c → 0 < Ceiling.energy v a c →
    (LeadingFields.Minimum (OddLattice.grid a) c v → (104 : ℝ)*Ceiling.energy v a c < Ceiling.casimir v a c) ∧
    (v.b=0 → LeadingFields.Slice (OddLattice.grid a) c v → (104 : ℝ)*Ceiling.energy v a c < Ceiling.casimir v a c) := by
  intro v a c hp hc he
  exact ⟨fun h => Ratio.fromSign lower hp hc h he,
    fun b h => Ratio.fromSlice lower hp hc b h he⟩

theorem sharp : ∀ m : ℝ, (104 : ℝ)<m → ¬ Ratio.Holds m := by
  intro m gt hm
  let t := (m-(104 : ℝ))/((104 : ℝ)-(48 : ℝ))
  have ht : 0<t := div_pos (sub_pos.mpr gt) (by norm_num)
  have hf : PlaneLimit.cubic (4*(1+t)) (0*(1+t)) (1*(1+t)) (3/28 : ℝ) < 0 := by
    rw [show PlaneLimit.cubic (4*(1+t)) (0*(1+t)) (1*(1+t)) (3/28 : ℝ) = -((157323/196 : ℝ)*t^1 + (5496/7 : ℝ)*t^2 + (192 : ℝ)*t^3) by
      unfold PlaneLimit.cubic
      ring]
    exact neg_neg_of_pos (by positivity)
  have hg : Ratio.secondCost (4*(1+t)) (0*(1+t)) (1*(1+t)) (3/28 : ℝ) < 0 := by
    rw [show Ratio.secondCost (4*(1+t)) (0*(1+t)) (1*(1+t)) (3/28 : ℝ) = -((157323/196 : ℝ)*t^1 + (5496/7 : ℝ)*t^2 + (192 : ℝ)*t^3) by
      unfold Ratio.secondCost
      unfold PlaneLimit.cubic
      ring]
    exact neg_neg_of_pos (by positivity)
  have bad := hm (4*(1+t)) (0*(1+t)) (1*(1+t)) (3/28 : ℝ) (by positivity) (by positivity) (by positivity) (by positivity) hf hg
  unfold t at bad
  linarith

theorem upper : ¬ Ratio.Holds (522/5 : ℝ) := by
  intro hm
  have hf : PlaneLimit.cubic (4 : ℝ) (0 : ℝ) (1 : ℝ) (5/47 : ℝ) < 0 := by norm_num [PlaneLimit.cubic]
  have hg : Ratio.secondCost (4 : ℝ) (0 : ℝ) (1 : ℝ) (5/47 : ℝ) < 0 := by norm_num [Ratio.secondCost,PlaneLimit.cubic]
  have bad := hm (4 : ℝ) (0 : ℝ) (1 : ℝ) (5/47 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf hg
  norm_num at bad

theorem constraints :
    (Ratio.Holds (104 : ℝ)) ∧
    (∀ (v : ScaleOrbit.Point) (a c : ℝ), LeadingFields.Periods v →
    0 ≤ c → 0 < Ceiling.energy v a c →
    (LeadingFields.Minimum (OddLattice.grid a) c v → (104 : ℝ)*Ceiling.energy v a c < Ceiling.casimir v a c) ∧
    (v.b=0 → LeadingFields.Slice (OddLattice.grid a) c v → (104 : ℝ)*Ceiling.energy v a c < Ceiling.casimir v a c)) ∧
    (∀ m : ℝ, (104 : ℝ)<m → ¬ Ratio.Holds m) ∧
    (¬ Ratio.Holds (522/5 : ℝ)) :=
  ⟨lower, physical, sharp, upper⟩

end Generated

#print axioms Generated.constraints
#print axioms PlaneContraction.square
#print axioms PlaneContraction.derivs
#print axioms PlaneContraction.volEq
#print axioms PlaneContraction.blockEq
#print axioms PlaneContraction.periods
#print axioms PlaneContraction.compareBlock
#print axioms PlaneContraction.sumBound
#print axioms PlaneContraction.commute
#print axioms PlaneContraction.energy
#print axioms PlaneContraction.shiftEnergy
#print axioms PlaneContraction.majorant
#print axioms PlaneContraction.zero
#print axioms PlaneContraction.derivative
#print axioms PlaneContraction.tangent
#print axioms PlaneContraction.complete
#print axioms PlaneContraction.discriminant
#print axioms PlaneContraction.matrix
#print axioms PlaneContraction.identity
#print axioms PlaneContraction.restriction
#print axioms PlaneContraction.sum_eq
#print axioms PlaneContraction.small
#print axioms PlaneContraction.coupled
#print axioms PlaneContraction.variation
#print axioms PlaneContraction.compare
#print axioms PlaneContraction.stress
#print axioms PlaneContraction.secondBound
#print axioms PlaneContraction.strict
#print axioms PlaneContraction.paired
#print axioms PlaneContraction.sliceState
#print axioms PlaneLimit.condition
#print axioms PlaneLimit.result
#print axioms PlaneLimit.restricted
#print axioms PlaneLimit.fromSlice
#print axioms PlaneLimit.fromSign
#print axioms Ratio.lower
#print axioms Ratio.both
#print axioms Ratio.reduced
#print axioms Ratio.fromSlice
#print axioms Ratio.fromSign
#print axioms Ratio.monotone
#print axioms Ratio.pathOutside
