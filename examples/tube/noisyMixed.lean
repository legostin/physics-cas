-- Compiled projections, representative signs and endpoint comparisons.
-- Tensor reduction, interval transport and data translation are external.
import PhysicsCAS.Tube

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (-1/5 : ℝ) * (1 : ℝ) + (-1/25 : ℝ) * (-1 : ℝ) ≤ (-199/1250 : ℝ) ∧
  (1/5 : ℝ) * (1 : ℝ) + (1/25 : ℝ) * (-1 : ℝ) ≤ (201/1250 : ℝ) ∧
  (-4/5 : ℝ) * (1 : ℝ) + (-16/25 : ℝ) * (-1 : ℝ) ≤ (-799/5000 : ℝ) ∧
  (4/5 : ℝ) * (1 : ℝ) + (16/25 : ℝ) * (-1 : ℝ) ≤ (801/5000 : ℝ) ∧
  (-1 : ℝ) * (1 : ℝ) + (0 : ℝ) * (-1 : ℝ) ≤ (-124001/125000 : ℝ) ∧
  (1 : ℝ) * (1 : ℝ) + (0 : ℝ) * (-1 : ℝ) ≤ (126001/125000 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  ∀ z0 z1 : ℝ, (-1/5 : ℝ) * z0 + (-1/25 : ℝ) * z1 ≤ (-199/1250 : ℝ) →
  (4/5 : ℝ) * z0 + (16/25 : ℝ) * z1 ≤ (801/5000 : ℝ) →
  (-1 : ℝ) * z0 ≤ (-2387/2400 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 h0 h1
  linear_combination (20/3 : ℝ) * h0 + (5/12 : ℝ) * h1

def claim2 : Prop :=
  ∀ z0 z1 : ℝ, (1/5 : ℝ) * z0 + (1/25 : ℝ) * z1 ≤ (201/1250 : ℝ) →
  (-4/5 : ℝ) * z0 + (-16/25 : ℝ) * z1 ≤ (-799/5000 : ℝ) →
  (1 : ℝ) * z0 ≤ (2413/2400 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 z1 h0 h1
  linear_combination (20/3 : ℝ) * h0 + (5/12 : ℝ) * h1

def claim3 : Prop :=
  ∀ z0 z1 : ℝ, (1/5 : ℝ) * z0 + (1/25 : ℝ) * z1 ≤ (201/1250 : ℝ) →
  (-4/5 : ℝ) * z0 + (-16/25 : ℝ) * z1 ≤ (-799/5000 : ℝ) →
  (-1 : ℝ) * z1 ≤ (2417/2400 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro z0 z1 h0 h1
  linear_combination (25/3 : ℝ) * h0 + (25/12 : ℝ) * h1

def claim4 : Prop :=
  ∀ z0 z1 : ℝ, (-1/5 : ℝ) * z0 + (-1/25 : ℝ) * z1 ≤ (-199/1250 : ℝ) →
  (4/5 : ℝ) * z0 + (16/25 : ℝ) * z1 ≤ (801/5000 : ℝ) →
  (1 : ℝ) * z1 ≤ (-2383/2400 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro z0 z1 h0 h1
  linear_combination (25/3 : ℝ) * h0 + (25/12 : ℝ) * h1

def claim5 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x → x ≤ (1 : ℝ) → 0 ≤ (1/2 : ℝ) * x^0 + (1 : ℝ) * x^1 + (-1 : ℝ) * x^2

private theorem check5 : claim5 := by
  unfold claim5
  intro x h k
  refine ScaleLaw.segment 2 (by norm_num) (fun s t => (1/2 : ℝ) * s^0 * t^2 + (2 : ℝ) * s^1 * t^1 + (1/2 : ℝ) * s^2 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim6 : Prop :=
  0 < (1/2 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x → x ≤ (1 : ℝ) → 0 ≤ (1 : ℝ) * x^0

private theorem check7 : claim7 := by
  unfold claim7
  intro x h k
  norm_num

def claim8 : Prop :=
  0 < (1 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x → x ≤ (1 : ℝ) → 0 ≤ (7/4 : ℝ) * x^0 + (-4 : ℝ) * x^1 + (3 : ℝ) * x^2 + (2 : ℝ) * x^3 + (-1 : ℝ) * x^4

private theorem check9 : claim9 := by
  unfold claim9
  intro x h k
  refine ScaleLaw.segment 4 (by norm_num) (fun s t => (7/4 : ℝ) * s^0 * t^4 + (3 : ℝ) * s^1 * t^3 + (3/2 : ℝ) * s^2 * t^2 + (3 : ℝ) * s^3 * t^1 + (7/4 : ℝ) * s^4 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim10 : Prop :=
  0 < (1/4 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  ((40438434745717303907/18735507868313595107 : ℝ))^2 < (62500/10201 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  ((19278434758643771293/40658071115758801693 : ℝ))^2 < (62500/10201 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  ∀ x : ℝ, (0 : ℝ) ≤ x → x ≤ (1 : ℝ) → 0 ≤ (239669/70560 : ℝ) * x^0 + (-16 : ℝ) * x^1 + (28 : ℝ) * x^2 + (-16 : ℝ) * x^3 + (-11 : ℝ) * x^4 + (20 : ℝ) * x^5 + (-2 : ℝ) * x^6 + (-4 : ℝ) * x^7 + (1 : ℝ) * x^8

private theorem check13 : claim13 := by
  unfold claim13
  intro x h k
  refine ScaleLaw.segment 8 (by norm_num) (fun s t => (239669/70560 : ℝ) * s^0 * t^8 + (98549/8820 : ℝ) * s^1 * t^7 + (27989/2520 : ℝ) * s^2 * t^6 + (7829/1260 : ℝ) * s^3 * t^5 + (6821/1008 : ℝ) * s^4 * t^4 + (7829/1260 : ℝ) * s^5 * t^3 + (27989/2520 : ℝ) * s^6 * t^2 + (98549/8820 : ℝ) * s^7 * t^1 + (239669/70560 : ℝ) * s^8 * t^0) ?_ ?_ h k
  · intro s t hs ht
    positivity
  · ring

def claim14 : Prop :=
  0 < (6821/70560 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  (1-(11/336 : ℝ))/(5/2 : ℝ) + (11/336 : ℝ)*(5/2 : ℝ) = (15/32 : ℝ) ∧ 0 < (2*(11/336 : ℝ)-1)*(2*(11/336 : ℝ)*(5/2 : ℝ)-(15/32 : ℝ)) ∧ (62500/10201 : ℝ) ≤ (5/2 : ℝ)^2 ∧ (5/2 : ℝ)^2 ≤ (10201/1600 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

theorem constraints : ((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ claim7))) ∧ (((claim8 ∧ claim9) ∧ (claim10 ∧ claim11)) ∧ ((claim12 ∧ claim13) ∧ (claim14 ∧ claim15)))) :=
  ⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, check7⟩⟩⟩, ⟨⟨⟨check8, check9⟩, ⟨check10, check11⟩⟩, ⟨⟨check12, check13⟩, ⟨check14, check15⟩⟩⟩⟩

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
