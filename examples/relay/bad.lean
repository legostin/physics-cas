-- Active lower bounds on the common level problem. For a two-signal obstruction,
-- also check the constant witness and the lower bound for all nonnegative gains.
-- Inputs, interval enclosures, LP construction and the physical law remain external.
import PhysicsCAS.Relay

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (0 : ℝ)^2 + (1 : ℝ)^2 = 1

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  0 ≤ (6 : ℝ) ∧ (6 : ℝ) ≤ (6 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  ∀ k d : ℝ, (16 : ℝ) - k*(1 : ℝ) ≤ d → d ≤ (4 : ℝ) + k*(1 : ℝ) → (6 : ℝ) ≤ k

private theorem check2 : claim2 := by
  unfold claim2
  intro k d hl hh
  linarith only [hl,hh]

def claim3 : Prop :=
  ∀ k d : ℝ, (16 : ℝ) - k*(1 : ℝ) ≤ d → d ≤ (4 : ℝ) + k*(1 : ℝ) → (6 : ℝ) ≤ k

private theorem check3 : claim3 := by
  unfold claim3
  intro k d hl hh
  linarith only [hl,hh]

def claim4 : Prop :=
  0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (0 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (6 : ℝ) + (-2 : ℝ) * c ≤ k → (-6 : ℝ) + (2 : ℝ) * c ≤ k → (0 : ℝ) ≤ k

private theorem check5 : claim5 := by
  unfold claim5
  intro c k hc h0 h1
  linarith only [hc,h0,h1]

def claim6 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (6 : ℝ) + (2 : ℝ) * c ≤ k → (6 : ℝ) ≤ k

private theorem check6 : claim6 := by
  unfold claim6
  intro c k hc h0
  linarith only [hc,h0]

def claim7 : Prop :=
  0 ≤ (9/2 : ℝ) ∧ (9/2 : ℝ) ≤ (9/2 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  ∀ k d : ℝ, (7 : ℝ) - k*(1 : ℝ) ≤ d → d ≤ (-2 : ℝ) + k*(1 : ℝ) → (9/2 : ℝ) ≤ k

private theorem check8 : claim8 := by
  unfold claim8
  intro k d hl hh
  linarith only [hl,hh]

def claim9 : Prop :=
  ∀ k d : ℝ, (7 : ℝ) - k*(1 : ℝ) ≤ d → d ≤ (-2 : ℝ) + k*(1 : ℝ) → (9/2 : ℝ) ≤ k

private theorem check9 : claim9 := by
  unfold claim9
  intro k d hl hh
  linarith only [hl,hh]

def claim10 : Prop :=
  0 ≤ (13/2 : ℝ) ∧ (13/2 : ℝ) ≤ (13/2 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  ∀ k d : ℝ, (11 : ℝ) - k*(1 : ℝ) ≤ d → d ≤ (-2 : ℝ) + k*(1 : ℝ) → (13/2 : ℝ) ≤ k

private theorem check11 : claim11 := by
  unfold claim11
  intro k d hl hh
  linarith only [hl,hh]

def claim12 : Prop :=
  ∀ k d : ℝ, (11 : ℝ) - k*(1 : ℝ) ≤ d → d ≤ (-2 : ℝ) + k*(1 : ℝ) → (13/2 : ℝ) ≤ k

private theorem check12 : claim12 := by
  unfold claim12
  intro k d hl hh
  linarith only [hl,hh]

def claim13 : Prop :=
  0 ≤ (4 : ℝ) ∧ (4 : ℝ) ≤ (4 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  ∀ k d : ℝ, (6 : ℝ) - k*(1 : ℝ) ≤ d → d ≤ (-2 : ℝ) + k*(1 : ℝ) → (4 : ℝ) ≤ k

private theorem check14 : claim14 := by
  unfold claim14
  intro k d hl hh
  linarith only [hl,hh]

def claim15 : Prop :=
  ∀ k d : ℝ, (6 : ℝ) - k*(1 : ℝ) ≤ d → d ≤ (-2 : ℝ) + k*(1 : ℝ) → (4 : ℝ) ≤ k

private theorem check15 : claim15 := by
  unfold claim15
  intro k d hl hh
  linarith only [hl,hh]

def claim16 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (9/2 : ℝ) + (-1 : ℝ) * c ≤ k → (2 : ℝ) + (1 : ℝ) * c ≤ k → (13/4 : ℝ) ≤ k

private theorem check16 : claim16 := by
  unfold claim16
  intro c k hc h0 h1
  linarith only [hc,h0,h1]

def claim17 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (9/2 : ℝ) + (1 : ℝ) * c ≤ k → (9/2 : ℝ) ≤ k

private theorem check17 : claim17 := by
  unfold claim17
  intro c k hc h0
  linarith only [hc,h0]

theorem constraints : ((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ (claim7 ∧ claim8)))) ∧ (((claim9 ∧ claim10) ∧ (claim11 ∧ claim12)) ∧ ((claim13 ∧ claim14) ∧ (claim15 ∧ (claim16 ∧ claim17))))) :=
  ⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, ⟨check7, check8⟩⟩⟩⟩, ⟨⟨⟨check9, check10⟩, ⟨check11, check12⟩⟩, ⟨⟨check13, check14⟩, ⟨check15, ⟨check16, check17⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms RelayLaw.necessary
#print axioms RelayLaw.sufficient
#print axioms RelayLaw.every
#print axioms RelayLaw.pairs
#print axioms RelayLaw.inverse
#print axioms RelayLaw.lower
#print axioms RelayLaw.adverse
#print axioms RelayLaw.cone
#print axioms RelayLaw.mix
#print axioms RelayLaw.retain
