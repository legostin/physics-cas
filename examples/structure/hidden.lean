-- Static action samples and compiled interval inequalities.
-- Translation from the physical model to these coefficients is external.
import PhysicsCAS.Structure

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

noncomputable def kernel0_0 (z : ℝ) : ℝ := ((1 : ℝ) * (36/25 : ℝ) * (1 : ℝ) * (1 : ℝ) / (z + (9/100 : ℝ))) + ((1 : ℝ) * (1/25 : ℝ) * (8 : ℝ) * (8 : ℝ) / (z + (25 : ℝ))) + (1/7 : ℝ) * z^0

def claim0 : Prop :=
  kernel0_0 (1/4 : ℝ) = (1345989/300475 : ℝ) ∧
  kernel0_0 (1/2 : ℝ) = (1413289/526575 : ℝ) ∧
  kernel0_0 (1 : ℝ) = (387441/247975 : ℝ) ∧
  kernel0_0 (2 : ℝ) = (915107/987525 : ℝ) ∧
  kernel0_0 (4 : ℝ) = (1210557/2075675 : ℝ) ∧
  kernel0_0 (9 : ℝ) = (113149/300475 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num [kernel0_0]

noncomputable def kernel0_1 (z : ℝ) : ℝ := ((1 : ℝ) * (36/25 : ℝ) * (1 : ℝ) * (-1 : ℝ) / (z + (9/100 : ℝ))) + ((1 : ℝ) * (1/25 : ℝ) * (8 : ℝ) * (17 : ℝ) / (z + (25 : ℝ))) + (-2/3 : ℝ) * z^0

def claim1 : Prop :=
  kernel0_1 (1/4 : ℝ) = (-603506/128775 : ℝ) ∧
  kernel0_1 (1/2 : ℝ) = (-12806/4425 : ℝ) ∧
  kernel0_1 (1 : ℝ) = (-189014/106275 : ℝ) ∧
  kernel0_1 (2 : ℝ) = (-162826/141075 : ℝ) ∧
  kernel0_1 (4 : ℝ) = (-739378/889575 : ℝ) ∧
  kernel0_1 (9 : ℝ) = (-5038/7575 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num [kernel0_1]

noncomputable def kernel1_1 (z : ℝ) : ℝ := ((1 : ℝ) * (36/25 : ℝ) * (-1 : ℝ) * (-1 : ℝ) / (z + (9/100 : ℝ))) + ((-1 : ℝ) * (1/9 : ℝ) * (1 : ℝ) * (1 : ℝ) / (z + (1 : ℝ))) + ((1 : ℝ) * (1/25 : ℝ) * (17 : ℝ) * (17 : ℝ) / (z + (25 : ℝ))) + (1/9 : ℝ) * z^0

def claim2 : Prop :=
  kernel1_1 (1/4 : ℝ) = (1821653/386325 : ℝ) ∧
  kernel1_1 (1/2 : ℝ) = (116729/39825 : ℝ) ∧
  kernel1_1 (1 : ℝ) = (580667/318825 : ℝ) ∧
  kernel1_1 (2 : ℝ) = (56017/47025 : ℝ) ∧
  kernel1_1 (4 : ℝ) = (2240629/2668725 : ℝ) ∧
  kernel1_1 (9 : ℝ) = (1511/2525 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num [kernel1_1]

def claim3 : Prop :=
  ∀ t : ℝ,
    (1024/11025 : ℝ) * (t + (1/2 : ℝ)) * (t + (1 : ℝ)) * (t + (2 : ℝ)) * (t + (4 : ℝ)) * (t + (9 : ℝ)) +
    (-64/357 : ℝ) * (t + (1/4 : ℝ)) * (t + (1 : ℝ)) * (t + (2 : ℝ)) * (t + (4 : ℝ)) * (t + (9 : ℝ)) +
    (1/9 : ℝ) * (t + (1/4 : ℝ)) * (t + (1/2 : ℝ)) * (t + (2 : ℝ)) * (t + (4 : ℝ)) * (t + (9 : ℝ)) +
    (-4/147 : ℝ) * (t + (1/4 : ℝ)) * (t + (1/2 : ℝ)) * (t + (1 : ℝ)) * (t + (4 : ℝ)) * (t + (9 : ℝ)) +
    (4/1575 : ℝ) * (t + (1/4 : ℝ)) * (t + (1/2 : ℝ)) * (t + (1 : ℝ)) * (t + (2 : ℝ)) * (t + (9 : ℝ)) +
    (-1/20825 : ℝ) * (t + (1/4 : ℝ)) * (t + (1/2 : ℝ)) * (t + (1 : ℝ)) * (t + (2 : ℝ)) * (t + (4 : ℝ)) = 1

private theorem check3 : claim3 := by
  unfold claim3
  intro t
  ring

def claim4 : Prop :=
  ∀ y0 y1 y2 y3 y4 y5 d0 : ℝ,
  (1345989/300475 : ℝ) ≤ y0 →
  y0 ≤ (1345989/300475 : ℝ) →
  (1413289/526575 : ℝ) ≤ y1 →
  y1 ≤ (1413289/526575 : ℝ) →
  (387441/247975 : ℝ) ≤ y2 →
  y2 ≤ (387441/247975 : ℝ) →
  (915107/987525 : ℝ) ≤ y3 →
  y3 ≤ (915107/987525 : ℝ) →
  (1210557/2075675 : ℝ) ≤ y4 →
  y4 ≤ (1210557/2075675 : ℝ) →
  (113149/300475 : ℝ) ≤ y5 →
  y5 ≤ (113149/300475 : ℝ) →
  0 ≤ d0 →
  d0 = 1 →
  (1038258070365223808/12249932566401033075 : ℝ) ≤ d0 * ((1024/11025 : ℝ) * y0 + (-64/357 : ℝ) * y1 + (1/9 : ℝ) * y2 + (-4/147 : ℝ) * y3 + (4/1575 : ℝ) * y4 + (-1/20825 : ℝ) * y5)

private theorem check4 : claim4 := by
  unfold claim4
  intro y0 y1 y2 y3 y4 y5 d0 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 hd0 total
  have l0 : (1038258070365223808/12249932566401033075 : ℝ) ≤ (1024/11025 : ℝ) * y0 + (-64/357 : ℝ) * y1 + (1/9 : ℝ) * y2 + (-4/147 : ℝ) * y3 + (4/1575 : ℝ) * y4 + (-1/20825 : ℝ) * y5 := by
    linear_combination (1024/11025 : ℝ) * a0 + (64/357 : ℝ) * b1 + (1/9 : ℝ) * a2 + (4/147 : ℝ) * b3 + (4/1575 : ℝ) * a4 + (1/20825 : ℝ) * b5
  have m0 := mul_le_mul_of_nonneg_left l0 hd0
  linear_combination m0 + (-1038258070365223808/12249932566401033075 : ℝ) * total

def claim5 : Prop :=
  ∀ y0 y1 y2 y3 y4 y5 d0 : ℝ,
  (1821653/386325 : ℝ) ≤ y0 →
  y0 ≤ (1821653/386325 : ℝ) →
  (116729/39825 : ℝ) ≤ y1 →
  y1 ≤ (116729/39825 : ℝ) →
  (580667/318825 : ℝ) ≤ y2 →
  y2 ≤ (580667/318825 : ℝ) →
  (56017/47025 : ℝ) ≤ y3 →
  y3 ≤ (56017/47025 : ℝ) →
  (2240629/2668725 : ℝ) ≤ y4 →
  y4 ≤ (2240629/2668725 : ℝ) →
  (1511/2525 : ℝ) ≤ y5 →
  y5 ≤ (1511/2525 : ℝ) →
  0 ≤ d0 →
  d0 = 1 →
  (304658405287282672/3602921343059127375 : ℝ) ≤ d0 * ((1024/11025 : ℝ) * y0 + (-64/357 : ℝ) * y1 + (1/9 : ℝ) * y2 + (-4/147 : ℝ) * y3 + (4/1575 : ℝ) * y4 + (-1/20825 : ℝ) * y5)

private theorem check5 : claim5 := by
  unfold claim5
  intro y0 y1 y2 y3 y4 y5 d0 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 hd0 total
  have l0 : (304658405287282672/3602921343059127375 : ℝ) ≤ (1024/11025 : ℝ) * y0 + (-64/357 : ℝ) * y1 + (1/9 : ℝ) * y2 + (-4/147 : ℝ) * y3 + (4/1575 : ℝ) * y4 + (-1/20825 : ℝ) * y5 := by
    linear_combination (1024/11025 : ℝ) * a0 + (64/357 : ℝ) * b1 + (1/9 : ℝ) * a2 + (4/147 : ℝ) * b3 + (4/1575 : ℝ) * a4 + (1/20825 : ℝ) * b5
  have m0 := mul_le_mul_of_nonneg_left l0 hd0
  linear_combination m0 + (-304658405287282672/3602921343059127375 : ℝ) * total

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 ∧ claim4 ∧ claim5 :=
  ⟨check0, check1, check2, check3, check4, check5⟩

end Generated
#print axioms Generated.constraints
