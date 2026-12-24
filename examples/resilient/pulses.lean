-- Compiled bounds. Branch coverage and numerical enclosures are external.
import PhysicsCAS.Resilient

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (48/323323 : ℝ) * z0 + (243/1324331008 : ℝ) * z1 + (-48/323323 : ℝ) * z2 + (-243/1324331008 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (-256/969969 : ℝ) * z0 + (-1/969969 : ℝ) * z1 + (256/969969 : ℝ) * z2 + (1/969969 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (-1 : ℝ) * z1 + (1 : ℝ) * z3 ≤ (46189/5859375 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 z3 h0 h1
  linear_combination (189190144/75 : ℝ) * h0 + (35473152/25 : ℝ) * h1

def claim1 : Prop :=
  (46189/5859375 : ℝ) ≤ (1/20 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-48/323323 : ℝ) * z0 + (-243/1324331008 : ℝ) * z1 + (48/323323 : ℝ) * z2 + (243/1324331008 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (256/969969 : ℝ) * z0 + (1/969969 : ℝ) * z1 + (-256/969969 : ℝ) * z2 + (-1/969969 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (1 : ℝ) * z1 + (-1 : ℝ) * z3 ≤ (46189/5859375 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 z1 z2 z3 h0 h1
  linear_combination (189190144/75 : ℝ) * h0 + (35473152/25 : ℝ) * h1

def claim3 : Prop :=
  (46189/5859375 : ℝ) ≤ (1/20 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (64/969969 : ℝ) * z0 + (1/62078016 : ℝ) * z1 + (-64/969969 : ℝ) * z2 + (-1/62078016 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (-256/969969 : ℝ) * z0 + (-1/969969 : ℝ) * z1 + (256/969969 : ℝ) * z2 + (1/969969 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (-1 : ℝ) * z1 + (1 : ℝ) * z3 ≤ (323323/31250000 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro z0 z1 z2 z3 h0 h1
  linear_combination (20692672/5 : ℝ) * h0 + (5173168/5 : ℝ) * h1

def claim5 : Prop :=
  (323323/31250000 : ℝ) ≤ (1/20 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-64/969969 : ℝ) * z0 + (-1/62078016 : ℝ) * z1 + (64/969969 : ℝ) * z2 + (1/62078016 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (256/969969 : ℝ) * z0 + (1/969969 : ℝ) * z1 + (-256/969969 : ℝ) * z2 + (-1/969969 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (1 : ℝ) * z1 + (-1 : ℝ) * z3 ≤ (323323/31250000 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  intro z0 z1 z2 z3 h0 h1
  linear_combination (20692672/5 : ℝ) * h0 + (5173168/5 : ℝ) * h1

def claim7 : Prop :=
  (323323/31250000 : ℝ) ≤ (1/20 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (28/138567 : ℝ) * z0 + (16807/36324507648 : ℝ) * z1 + (-28/138567 : ℝ) * z2 + (-16807/36324507648 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (-256/969969 : ℝ) * z0 + (-1/969969 : ℝ) * z1 + (256/969969 : ℝ) * z2 + (1/969969 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (-1 : ℝ) * z1 + (1 : ℝ) * z3 ≤ (739024/68359375 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  intro z0 z1 z2 z3 h0 h1
  linear_combination (12108169216/3955 : ℝ) * h0 + (1324331008/565 : ℝ) * h1

def claim9 : Prop :=
  (739024/68359375 : ℝ) ≤ (1/20 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-28/138567 : ℝ) * z0 + (-16807/36324507648 : ℝ) * z1 + (28/138567 : ℝ) * z2 + (16807/36324507648 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (256/969969 : ℝ) * z0 + (1/969969 : ℝ) * z1 + (-256/969969 : ℝ) * z2 + (-1/969969 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (1 : ℝ) * z1 + (-1 : ℝ) * z3 ≤ (739024/68359375 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  intro z0 z1 z2 z3 h0 h1
  linear_combination (12108169216/3955 : ℝ) * h0 + (1324331008/565 : ℝ) * h1

def claim11 : Prop :=
  (739024/68359375 : ℝ) ≤ (1/20 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (64/969969 : ℝ) * z0 + (1/62078016 : ℝ) * z1 + (-64/969969 : ℝ) * z2 + (-1/62078016 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (-28/138567 : ℝ) * z0 + (-16807/36324507648 : ℝ) * z1 + (28/138567 : ℝ) * z2 + (16807/36324507648 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (-1 : ℝ) * z1 + (1 : ℝ) * z3 ≤ (268736/13671875 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  intro z0 z1 z2 z3 h0 h1
  linear_combination (37044224/5 : ℝ) * h0 + (84672512/35 : ℝ) * h1

def claim13 : Prop :=
  (268736/13671875 : ℝ) ≤ (1/20 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-64/969969 : ℝ) * z0 + (-1/62078016 : ℝ) * z1 + (64/969969 : ℝ) * z2 + (1/62078016 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (28/138567 : ℝ) * z0 + (16807/36324507648 : ℝ) * z1 + (-28/138567 : ℝ) * z2 + (-16807/36324507648 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (1 : ℝ) * z1 + (-1 : ℝ) * z3 ≤ (268736/13671875 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  intro z0 z1 z2 z3 h0 h1
  linear_combination (37044224/5 : ℝ) * h0 + (84672512/35 : ℝ) * h1

def claim15 : Prop :=
  (268736/13671875 : ℝ) ≤ (1/20 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  (268736/13671875 : ℝ) ≤ (1/20 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  (268736/13671875 : ℝ) ≤ (1/20 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (48/323323 : ℝ) * z0 + (243/1324331008 : ℝ) * z1 + (-48/323323 : ℝ) * z2 + (-243/1324331008 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (-28/138567 : ℝ) * z0 + (-16807/36324507648 : ℝ) * z1 + (28/138567 : ℝ) * z2 + (16807/36324507648 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (-1 : ℝ) * z1 + (1 : ℝ) * z3 ≤ (909568/41015625 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  intro z0 z1 z2 z3 h0 h1
  linear_combination (95879168/15 : ℝ) * h0 + (164364288/35 : ℝ) * h1

def claim19 : Prop :=
  (909568/41015625 : ℝ) ≤ (1/20 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-48/323323 : ℝ) * z0 + (-243/1324331008 : ℝ) * z1 + (48/323323 : ℝ) * z2 + (243/1324331008 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (28/138567 : ℝ) * z0 + (16807/36324507648 : ℝ) * z1 + (-28/138567 : ℝ) * z2 + (-16807/36324507648 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (1 : ℝ) * z1 + (-1 : ℝ) * z3 ≤ (909568/41015625 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  intro z0 z1 z2 z3 h0 h1
  linear_combination (95879168/15 : ℝ) * h0 + (164364288/35 : ℝ) * h1

def claim21 : Prop :=
  (909568/41015625 : ℝ) ≤ (1/20 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (64/969969 : ℝ) * z0 + (1/62078016 : ℝ) * z1 + (-64/969969 : ℝ) * z2 + (-1/62078016 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (-48/323323 : ℝ) * z0 + (-243/1324331008 : ℝ) * z1 + (48/323323 : ℝ) * z2 + (243/1324331008 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (-1 : ℝ) * z1 + (1 : ℝ) * z3 ≤ (1293292/29296875 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  intro z0 z1 z2 z3 h0 h1
  linear_combination (76403712/5 : ℝ) * h0 + (101871616/15 : ℝ) * h1

def claim23 : Prop :=
  (1293292/29296875 : ℝ) ≤ (1/20 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-64/969969 : ℝ) * z0 + (-1/62078016 : ℝ) * z1 + (64/969969 : ℝ) * z2 + (1/62078016 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (48/323323 : ℝ) * z0 + (243/1324331008 : ℝ) * z1 + (-48/323323 : ℝ) * z2 + (-243/1324331008 : ℝ) * z3 ≤ (1/500000000 : ℝ) →
  (1 : ℝ) * z1 + (-1 : ℝ) * z3 ≤ (1293292/29296875 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  intro z0 z1 z2 z3 h0 h1
  linear_combination (76403712/5 : ℝ) * h0 + (101871616/15 : ℝ) * h1

def claim25 : Prop :=
  (1293292/29296875 : ℝ) ≤ (1/20 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  (323323/31250000 : ℝ) ≤ (1/20 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

def claim27 : Prop :=
  (323323/31250000 : ℝ) ≤ (1/20 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  norm_num

def claim28 : Prop :=
  (739024/68359375 : ℝ) ≤ (1/20 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  (739024/68359375 : ℝ) ≤ (1/20 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  norm_num

def claim30 : Prop :=
  (268736/13671875 : ℝ) ≤ (1/20 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  (268736/13671875 : ℝ) ≤ (1/20 : ℝ)

private theorem check31 : claim31 := by
  unfold claim31
  norm_num

def claim32 : Prop :=
  (268736/13671875 : ℝ) ≤ (1/20 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  norm_num

def claim33 : Prop :=
  (268736/13671875 : ℝ) ≤ (1/20 : ℝ)

private theorem check33 : claim33 := by
  unfold claim33
  norm_num

def claim34 : Prop :=
  (909568/41015625 : ℝ) ≤ (1/20 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  norm_num

def claim35 : Prop :=
  (909568/41015625 : ℝ) ≤ (1/20 : ℝ)

private theorem check35 : claim35 := by
  unfold claim35
  norm_num

def claim36 : Prop :=
  (1293292/29296875 : ℝ) ≤ (1/20 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  norm_num

def claim37 : Prop :=
  (1293292/29296875 : ℝ) ≤ (1/20 : ℝ)

private theorem check37 : claim37 := by
  unfold claim37
  norm_num

theorem constraints : (((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ (claim7 ∧ claim8)))) ∧ (((claim9 ∧ claim10) ∧ (claim11 ∧ (claim12 ∧ claim13))) ∧ ((claim14 ∧ claim15) ∧ (claim16 ∧ (claim17 ∧ claim18))))) ∧ ((((claim19 ∧ claim20) ∧ (claim21 ∧ claim22)) ∧ ((claim23 ∧ claim24) ∧ (claim25 ∧ (claim26 ∧ claim27)))) ∧ (((claim28 ∧ claim29) ∧ (claim30 ∧ (claim31 ∧ claim32))) ∧ ((claim33 ∧ claim34) ∧ (claim35 ∧ (claim36 ∧ claim37)))))) :=
  ⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, ⟨check7, check8⟩⟩⟩⟩, ⟨⟨⟨check9, check10⟩, ⟨check11, ⟨check12, check13⟩⟩⟩, ⟨⟨check14, check15⟩, ⟨check16, ⟨check17, check18⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check19, check20⟩, ⟨check21, check22⟩⟩, ⟨⟨check23, check24⟩, ⟨check25, ⟨check26, check27⟩⟩⟩⟩, ⟨⟨⟨check28, check29⟩, ⟨check30, ⟨check31, check32⟩⟩⟩, ⟨⟨check33, check34⟩, ⟨check35, ⟨check36, check37⟩⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Resilient.overlap
#print axioms Resilient.hide
#print axioms Resilient.expose
#print axioms Resilient.branch
#print axioms Resilient.critical
#print axioms Resilient.deceleration
#print axioms Resilient.crossing
#print axioms Resilient.secants
#print axioms Resilient.derivativeRatio
#print axioms Resilient.slopeBound
