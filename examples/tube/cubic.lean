-- Compiled projections, representative signs and endpoint comparisons.
-- Tensor reduction, interval transport and data translation are external.
import PhysicsCAS.Tube

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 : ℝ, (1/3 : ℝ) * z0 + (1/9 : ℝ) * z1 ≤ (49/216 : ℝ) →
  (-2/3 : ℝ) * z0 + (-4/9 : ℝ) * z1 ≤ (-7/27 : ℝ) →
  (16/21 : ℝ) * z0 + (88/21 : ℝ) * z1 ≤ (-64/21 : ℝ) →
  (0 : ℝ) ≤ (-23/9801 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 h0 h1 h2
  linear_combination (232/363 : ℝ) * h0 + (124/363 : ℝ) * h1 + (7/363 : ℝ) * h2

def claim1 : Prop :=
  (-23/9801 : ℝ) < 0

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  (-1/3 : ℝ) * (1 : ℝ) + (-1/9 : ℝ) * (-1 : ℝ) + (-1/27 : ℝ) * (1/8 : ℝ) ≤ (-49/216 : ℝ) ∧
  (1/3 : ℝ) * (1 : ℝ) + (1/9 : ℝ) * (-1 : ℝ) + (1/27 : ℝ) * (1/8 : ℝ) ≤ (49/216 : ℝ) ∧
  (-2/3 : ℝ) * (1 : ℝ) + (-4/9 : ℝ) * (-1 : ℝ) + (-8/27 : ℝ) * (1/8 : ℝ) ≤ (-7/27 : ℝ) ∧
  (2/3 : ℝ) * (1 : ℝ) + (4/9 : ℝ) * (-1 : ℝ) + (8/27 : ℝ) * (1/8 : ℝ) ≤ (7/27 : ℝ) ∧
  (16/21 : ℝ) * (1 : ℝ) + (88/21 : ℝ) * (-1 : ℝ) + (64/21 : ℝ) * (1/8 : ℝ) ≤ (-64/21 : ℝ) ∧
  (-16/21 : ℝ) * (1 : ℝ) + (-88/21 : ℝ) * (-1 : ℝ) + (-64/21 : ℝ) * (1/8 : ℝ) ≤ (64/21 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1/3 : ℝ) * z0 + (1/9 : ℝ) * z1 + (1/27 : ℝ) * z2 ≤ (49/216 : ℝ) →
  (-2/3 : ℝ) * z0 + (-4/9 : ℝ) * z1 + (-8/27 : ℝ) * z2 ≤ (-7/27 : ℝ) →
  (16/21 : ℝ) * z0 + (88/21 : ℝ) * z1 + (64/21 : ℝ) * z2 ≤ (-64/21 : ℝ) →
  (-1 : ℝ) * z0 ≤ (-1 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro z0 z1 z2 h0 h1 h2
  linear_combination (36/23 : ℝ) * h0 + (117/46 : ℝ) * h1 + (21/92 : ℝ) * h2

def claim4 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1/3 : ℝ) * z0 + (-1/9 : ℝ) * z1 + (-1/27 : ℝ) * z2 ≤ (-49/216 : ℝ) →
  (2/3 : ℝ) * z0 + (4/9 : ℝ) * z1 + (8/27 : ℝ) * z2 ≤ (7/27 : ℝ) →
  (-16/21 : ℝ) * z0 + (-88/21 : ℝ) * z1 + (-64/21 : ℝ) * z2 ≤ (64/21 : ℝ) →
  (1 : ℝ) * z0 ≤ (1 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro z0 z1 z2 h0 h1 h2
  linear_combination (36/23 : ℝ) * h0 + (117/46 : ℝ) * h1 + (21/92 : ℝ) * h2

def claim5 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1/3 : ℝ) * z0 + (-1/9 : ℝ) * z1 + (-1/27 : ℝ) * z2 ≤ (-49/216 : ℝ) →
  (2/3 : ℝ) * z0 + (4/9 : ℝ) * z1 + (8/27 : ℝ) * z2 ≤ (7/27 : ℝ) →
  (-16/21 : ℝ) * z0 + (-88/21 : ℝ) * z1 + (-64/21 : ℝ) * z2 ≤ (64/21 : ℝ) →
  (-1 : ℝ) * z1 ≤ (1 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  intro z0 z1 z2 h0 h1 h2
  linear_combination (576/23 : ℝ) * h0 + (315/23 : ℝ) * h1 + (189/184 : ℝ) * h2

def claim6 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1/3 : ℝ) * z0 + (1/9 : ℝ) * z1 + (1/27 : ℝ) * z2 ≤ (49/216 : ℝ) →
  (-2/3 : ℝ) * z0 + (-4/9 : ℝ) * z1 + (-8/27 : ℝ) * z2 ≤ (-7/27 : ℝ) →
  (16/21 : ℝ) * z0 + (88/21 : ℝ) * z1 + (64/21 : ℝ) * z2 ≤ (-64/21 : ℝ) →
  (1 : ℝ) * z1 ≤ (-1 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  intro z0 z1 z2 h0 h1 h2
  linear_combination (576/23 : ℝ) * h0 + (315/23 : ℝ) * h1 + (189/184 : ℝ) * h2

def claim7 : Prop :=
  ∀ z0 z1 z2 : ℝ, (1/3 : ℝ) * z0 + (1/9 : ℝ) * z1 + (1/27 : ℝ) * z2 ≤ (49/216 : ℝ) →
  (-2/3 : ℝ) * z0 + (-4/9 : ℝ) * z1 + (-8/27 : ℝ) * z2 ≤ (-7/27 : ℝ) →
  (16/21 : ℝ) * z0 + (88/21 : ℝ) * z1 + (64/21 : ℝ) * z2 ≤ (-64/21 : ℝ) →
  (-1 : ℝ) * z2 ≤ (-1/8 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  intro z0 z1 z2 h0 h1 h2
  linear_combination (783/23 : ℝ) * h0 + (837/46 : ℝ) * h1 + (189/184 : ℝ) * h2

def claim8 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1/3 : ℝ) * z0 + (-1/9 : ℝ) * z1 + (-1/27 : ℝ) * z2 ≤ (-49/216 : ℝ) →
  (2/3 : ℝ) * z0 + (4/9 : ℝ) * z1 + (8/27 : ℝ) * z2 ≤ (7/27 : ℝ) →
  (-16/21 : ℝ) * z0 + (-88/21 : ℝ) * z1 + (-64/21 : ℝ) * z2 ≤ (64/21 : ℝ) →
  (1 : ℝ) * z2 ≤ (1/8 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  intro z0 z1 z2 h0 h1 h2
  linear_combination (783/23 : ℝ) * h0 + (837/46 : ℝ) * h1 + (189/184 : ℝ) * h2

def claim9 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x → x ≤ (1 : ℝ) → 0 ≤ (1/2 : ℝ) * x^0 + (1 : ℝ) * x^1 + (-1 : ℝ) * x^2 + (1/8 : ℝ) * x^3

private theorem check9 : claim9 := by
  unfold claim9
  intro x h k
  refine ScaleLaw.segment 3 (by norm_num) (fun s t => (1/2 : ℝ) * s^0 * t^3 + (5/2 : ℝ) * s^1 * t^2 + (5/2 : ℝ) * s^2 * t^1 + (5/8 : ℝ) * s^3 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim10 : Prop :=
  0 < (1/2 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x → x ≤ (1 : ℝ) → 0 ≤ (11/8 : ℝ) * x^0 + (-3/4 : ℝ) * x^1

private theorem check11 : claim11 := by
  unfold claim11
  intro x h k
  refine ScaleLaw.segment 1 (by norm_num) (fun s t => (11/8 : ℝ) * s^0 * t^1 + (5/8 : ℝ) * s^1 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim12 : Prop :=
  0 < (5/8 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x → x ≤ (1 : ℝ) → 0 ≤ (249/160 : ℝ) * x^0 + (-4 : ℝ) * x^1 + (33/8 : ℝ) * x^2 + (5/4 : ℝ) * x^3 + (-15/8 : ℝ) * x^4 + (1/2 : ℝ) * x^5 + (-1/32 : ℝ) * x^6

private theorem check13 : claim13 := by
  unfold claim13
  intro x h k
  refine ScaleLaw.segment 6 (by norm_num) (fun s t => (249/160 : ℝ) * s^0 * t^6 + (427/80 : ℝ) * s^1 * t^5 + (239/32 : ℝ) * s^2 * t^4 + (71/8 : ℝ) * s^3 * t^3 + (319/32 : ℝ) * s^4 * t^2 + (507/80 : ℝ) * s^5 * t^1 + (61/40 : ℝ) * s^6 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim14 : Prop :=
  0 < (71/160 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

theorem constraints : (((claim0 ∧ (claim1 ∧ claim2)) ∧ ((claim3 ∧ claim4) ∧ (claim5 ∧ claim6))) ∧ (((claim7 ∧ claim8) ∧ (claim9 ∧ claim10)) ∧ ((claim11 ∧ claim12) ∧ (claim13 ∧ claim14)))) :=
  ⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨⟨check3, check4⟩, ⟨check5, check6⟩⟩⟩, ⟨⟨⟨check7, check8⟩, ⟨check9, check10⟩⟩, ⟨⟨check11, check12⟩, ⟨check13, check14⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Tube.reconstruct
#print axioms Tube.geometry
#print axioms Tube.dual
#print axioms Tube.mixture
#print axioms Tube.branch
#print axioms Tube.source
#print axioms Tube.symmetric
#print axioms Tube.floor
#print axioms Tube.admissible
#print axioms Tube.paired
