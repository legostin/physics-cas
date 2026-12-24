-- Compiled bounds. Branch coverage and numerical enclosures are external.
import PhysicsCAS.Resilient

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (-122999999999/1000000000 : ℝ) < 0

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  (-192473316083/1293292000000000 : ℝ) < 0

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  ∀ z0 : ℝ, (-64/969969 : ℝ) * z0 ≤ (-122999999999/1000000000 : ℝ) →
  (48/323323 : ℝ) * z0 ≤ (192475902667/1293292000000000 : ℝ) →
  (0 : ℝ) ≤ (-178959184260593713/646646000000000 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 h0 h1
  linear_combination (9/4 : ℝ) * h0 + (1 : ℝ) * h1

def claim3 : Prop :=
  (-178959184260593713/646646000000000 : ℝ) < 0

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  ∀ z0 : ℝ, (48/323323 : ℝ) * z0 ≤ (192475902667/1293292000000000 : ℝ) →
  (-28/138567 : ℝ) * z0 ≤ (-2400263566241/11824384000000000 : ℝ) →
  (0 : ℝ) ≤ (-40788233/96307200000000 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro z0 h0 h1
  linear_combination (49/36 : ℝ) * h0 + (1 : ℝ) * h1

def claim5 : Prop :=
  (-40788233/96307200000000 : ℝ) < 0

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  ∀ z0 : ℝ, (-64/969969 : ℝ) * z0 ≤ (-122999999999/1000000000 : ℝ) →
  (28/138567 : ℝ) * z0 ≤ (2400287215009/11824384000000000 : ℝ) →
  (0 : ℝ) ≤ (-890819049535314563/2364876800000000 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  intro z0 h0 h1
  linear_combination (49/16 : ℝ) * h0 + (1 : ℝ) * h1

def claim7 : Prop :=
  (-890819049535314563/2364876800000000 : ℝ) < 0

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  ∀ z0 : ℝ, (-1/62078016 : ℝ) * z0 ≤ (-122999999999/1000000000 : ℝ) →
  (243/1324331008 : ℝ) * z0 ≤ (192475902667/1293292000000000 : ℝ) →
  (0 : ℝ) ≤ (-28991400361149854861/20692672000000000 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  intro z0 h0 h1
  linear_combination (729/64 : ℝ) * h0 + (1 : ℝ) * h1

def claim9 : Prop :=
  (-28991400361149854861/20692672000000000 : ℝ) < 0

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  ∀ z0 : ℝ, (-243/1324331008 : ℝ) * z0 ≤ (-192473316083/1293292000000000 : ℝ) →
  (16807/36324507648 : ℝ) * z0 ≤ (2400287215009/11824384000000000 : ℝ) →
  (0 : ℝ) ≤ (-335993132051/1950220800000000 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  intro z0 h0 h1
  linear_combination (117649/46656 : ℝ) * h0 + (1 : ℝ) * h1

def claim11 : Prop :=
  (-335993132051/1950220800000000 : ℝ) < 0

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  ∀ z0 : ℝ, (-1/62078016 : ℝ) * z0 ≤ (-122999999999/1000000000 : ℝ) →
  (16807/36324507648 : ℝ) * z0 ≤ (2400287215009/11824384000000000 : ℝ) →
  (0 : ℝ) ≤ (-133678597978594094039/37838028800000000 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  intro z0 h0 h1
  linear_combination (117649/4096 : ℝ) * h0 + (1 : ℝ) * h1

def claim13 : Prop :=
  (-133678597978594094039/37838028800000000 : ℝ) < 0

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  ∀ z0 z1 : ℝ, (-64/969969 : ℝ) * z0 + (-1/62078016 : ℝ) * z1 ≤ (-122999999999/1000000000 : ℝ) →
  (48/323323 : ℝ) * z0 + (243/1324331008 : ℝ) * z1 ≤ (192475902667/1293292000000000 : ℝ) →
  (-28/138567 : ℝ) * z0 + (-16807/36324507648 : ℝ) * z1 ≤ (-2400263566241/11824384000000000 : ℝ) →
  (0 : ℝ) ≤ (-835142860766515709/2086656000000000 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  intro z0 z1 h0 h1 h2
  linear_combination (833/256 : ℝ) * h0 + (539/192 : ℝ) * h1 + (1 : ℝ) * h2

def claim15 : Prop :=
  (-835142860766515709/2086656000000000 : ℝ) < 0

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  ∀ z0 z1 : ℝ, (48/323323 : ℝ) * z0 + (243/1324331008 : ℝ) * z1 ≤ (192475902667/1293292000000000 : ℝ) →
  (-256/969969 : ℝ) * z0 + (-1/969969 : ℝ) * z1 ≤ (-85999676677/323323000000000 : ℝ) →
  (-1 : ℝ) * z1 ≤ (-23391311/11718750 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  intro z0 z1 h0 h1
  linear_combination (189190144/75 : ℝ) * h0 + (35473152/25 : ℝ) * h1

def claim17 : Prop :=
  ∀ z0 z1 : ℝ, (-48/323323 : ℝ) * z0 + (-243/1324331008 : ℝ) * z1 ≤ (-192473316083/1293292000000000 : ℝ) →
  (256/969969 : ℝ) * z0 + (1/969969 : ℝ) * z1 ≤ (86000323323/323323000000000 : ℝ) →
  (1 : ℝ) * z1 ≤ (23483689/11718750 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  intro z0 z1 h0 h1
  linear_combination (189190144/75 : ℝ) * h0 + (35473152/25 : ℝ) * h1

def claim18 : Prop :=
  ∀ z0 z1 : ℝ, (-64/969969 : ℝ) * z0 + (-1/62078016 : ℝ) * z1 ≤ (-122999999999/1000000000 : ℝ) →
  (28/138567 : ℝ) * z0 + (16807/36324507648 : ℝ) * z1 ≤ (2400287215009/11824384000000000 : ℝ) →
  (-256/969969 : ℝ) * z0 + (-1/969969 : ℝ) * z1 ≤ (-85999676677/323323000000000 : ℝ) →
  (0 : ℝ) ≤ (-125828191022271599129/323646323000000000 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  intro z0 z1 h0 h1 h2
  linear_combination (452/143 : ℝ) * h0 + (16384/7007 : ℝ) * h1 + (1 : ℝ) * h2

def claim19 : Prop :=
  (-125828191022271599129/323646323000000000 : ℝ) < 0

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  ∀ z0 z1 : ℝ, (-64/969969 : ℝ) * z0 + (-1/62078016 : ℝ) * z1 ≤ (-122999999999/1000000000 : ℝ) →
  (48/323323 : ℝ) * z0 + (243/1324331008 : ℝ) * z1 ≤ (192475902667/1293292000000000 : ℝ) →
  (-256/969969 : ℝ) * z0 + (-1/969969 : ℝ) * z1 ≤ (-85999676677/323323000000000 : ℝ) →
  (0 : ℝ) ≤ (-477224491868394973/360274200000000 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  intro z0 z1 h0 h1 h2
  linear_combination (140/13 : ℝ) * h0 + (256/39 : ℝ) * h1 + (1 : ℝ) * h2

def claim21 : Prop :=
  (-477224491868394973/360274200000000 : ℝ) < 0

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-64/969969 : ℝ) * z0 + (-1/62078016 : ℝ) * z1 ≤ (-122999999999/1000000000 : ℝ) →
  (48/323323 : ℝ) * z0 + (243/1324331008 : ℝ) * z1 ≤ (192475902667/1293292000000000 : ℝ) →
  (-28/138567 : ℝ) * z0 + (-16807/36324507648 : ℝ) * z1 ≤ (-2400263566241/11824384000000000 : ℝ) →
  (0 : ℝ) ≤ (-835142860766515709/2086656000000000 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  intro z0 z1 z2 z3 h0 h1 h2
  linear_combination (833/256 : ℝ) * h0 + (539/192 : ℝ) * h1 + (1 : ℝ) * h2

def claim23 : Prop :=
  (-835142860766515709/2086656000000000 : ℝ) < 0

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-64/969969 : ℝ) * z2 + (-1/62078016 : ℝ) * z3 ≤ (-122999999999/1000000000 : ℝ) →
  (48/323323 : ℝ) * z2 + (243/1324331008 : ℝ) * z3 ≤ (192475902667/1293292000000000 : ℝ) →
  (-28/138567 : ℝ) * z2 + (-16807/36324507648 : ℝ) * z3 ≤ (-2400263566241/11824384000000000 : ℝ) →
  (0 : ℝ) ≤ (-835142860766515709/2086656000000000 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  intro z0 z1 z2 z3 h0 h1 h2
  linear_combination (833/256 : ℝ) * h0 + (539/192 : ℝ) * h1 + (1 : ℝ) * h2

def claim25 : Prop :=
  (-835142860766515709/2086656000000000 : ℝ) < 0

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (48/323323 : ℝ) * z0 + (243/1324331008 : ℝ) * z1 ≤ (192475902667/1293292000000000 : ℝ) →
  (-256/969969 : ℝ) * z0 + (-1/969969 : ℝ) * z1 ≤ (-85999676677/323323000000000 : ℝ) →
  (-48/323323 : ℝ) * z2 + (-243/1324331008 : ℝ) * z3 ≤ (-192473316083/1293292000000000 : ℝ) →
  (256/969969 : ℝ) * z2 + (1/969969 : ℝ) * z3 ≤ (86000323323/323323000000000 : ℝ) →
  (-1 : ℝ) * z1 + (1 : ℝ) * z3 ≤ (46189/5859375 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  intro z0 z1 z2 z3 h0 h1 h2 h3
  linear_combination (189190144/75 : ℝ) * h0 + (35473152/25 : ℝ) * h1 + (189190144/75 : ℝ) * h2 + (35473152/25 : ℝ) * h3

def claim27 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-48/323323 : ℝ) * z0 + (-243/1324331008 : ℝ) * z1 ≤ (-192473316083/1293292000000000 : ℝ) →
  (256/969969 : ℝ) * z0 + (1/969969 : ℝ) * z1 ≤ (86000323323/323323000000000 : ℝ) →
  (48/323323 : ℝ) * z2 + (243/1324331008 : ℝ) * z3 ≤ (192475902667/1293292000000000 : ℝ) →
  (-256/969969 : ℝ) * z2 + (-1/969969 : ℝ) * z3 ≤ (-85999676677/323323000000000 : ℝ) →
  (1 : ℝ) * z1 + (-1 : ℝ) * z3 ≤ (46189/5859375 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  intro z0 z1 z2 z3 h0 h1 h2 h3
  linear_combination (189190144/75 : ℝ) * h0 + (35473152/25 : ℝ) * h1 + (189190144/75 : ℝ) * h2 + (35473152/25 : ℝ) * h3

def claim28 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-64/969969 : ℝ) * z2 + (-1/62078016 : ℝ) * z3 ≤ (-122999999999/1000000000 : ℝ) →
  (28/138567 : ℝ) * z2 + (16807/36324507648 : ℝ) * z3 ≤ (2400287215009/11824384000000000 : ℝ) →
  (-256/969969 : ℝ) * z2 + (-1/969969 : ℝ) * z3 ≤ (-85999676677/323323000000000 : ℝ) →
  (0 : ℝ) ≤ (-125828191022271599129/323646323000000000 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  intro z0 z1 z2 z3 h0 h1 h2
  linear_combination (452/143 : ℝ) * h0 + (16384/7007 : ℝ) * h1 + (1 : ℝ) * h2

def claim29 : Prop :=
  (-125828191022271599129/323646323000000000 : ℝ) < 0

private theorem check29 : claim29 := by
  unfold claim29
  norm_num

def claim30 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-64/969969 : ℝ) * z2 + (-1/62078016 : ℝ) * z3 ≤ (-122999999999/1000000000 : ℝ) →
  (48/323323 : ℝ) * z2 + (243/1324331008 : ℝ) * z3 ≤ (192475902667/1293292000000000 : ℝ) →
  (-256/969969 : ℝ) * z2 + (-1/969969 : ℝ) * z3 ≤ (-85999676677/323323000000000 : ℝ) →
  (0 : ℝ) ≤ (-477224491868394973/360274200000000 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  intro z0 z1 z2 z3 h0 h1 h2
  linear_combination (140/13 : ℝ) * h0 + (256/39 : ℝ) * h1 + (1 : ℝ) * h2

def claim31 : Prop :=
  (-477224491868394973/360274200000000 : ℝ) < 0

private theorem check31 : claim31 := by
  unfold claim31
  norm_num

def claim32 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-64/969969 : ℝ) * z0 + (-1/62078016 : ℝ) * z1 ≤ (-122999999999/1000000000 : ℝ) →
  (28/138567 : ℝ) * z0 + (16807/36324507648 : ℝ) * z1 ≤ (2400287215009/11824384000000000 : ℝ) →
  (-256/969969 : ℝ) * z0 + (-1/969969 : ℝ) * z1 ≤ (-85999676677/323323000000000 : ℝ) →
  (0 : ℝ) ≤ (-125828191022271599129/323646323000000000 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  intro z0 z1 z2 z3 h0 h1 h2
  linear_combination (452/143 : ℝ) * h0 + (16384/7007 : ℝ) * h1 + (1 : ℝ) * h2

def claim33 : Prop :=
  (-125828191022271599129/323646323000000000 : ℝ) < 0

private theorem check33 : claim33 := by
  unfold claim33
  norm_num

def claim34 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-64/969969 : ℝ) * z0 + (-1/62078016 : ℝ) * z1 ≤ (-122999999999/1000000000 : ℝ) →
  (48/323323 : ℝ) * z0 + (243/1324331008 : ℝ) * z1 ≤ (192475902667/1293292000000000 : ℝ) →
  (-256/969969 : ℝ) * z0 + (-1/969969 : ℝ) * z1 ≤ (-85999676677/323323000000000 : ℝ) →
  (0 : ℝ) ≤ (-477224491868394973/360274200000000 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  intro z0 z1 z2 z3 h0 h1 h2
  linear_combination (140/13 : ℝ) * h0 + (256/39 : ℝ) * h1 + (1 : ℝ) * h2

def claim35 : Prop :=
  (-477224491868394973/360274200000000 : ℝ) < 0

private theorem check35 : claim35 := by
  unfold claim35
  norm_num

theorem constraints : (((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ (claim7 ∧ claim8)))) ∧ (((claim9 ∧ claim10) ∧ (claim11 ∧ claim12)) ∧ ((claim13 ∧ claim14) ∧ (claim15 ∧ (claim16 ∧ claim17))))) ∧ ((((claim18 ∧ claim19) ∧ (claim20 ∧ claim21)) ∧ ((claim22 ∧ claim23) ∧ (claim24 ∧ (claim25 ∧ claim26)))) ∧ (((claim27 ∧ claim28) ∧ (claim29 ∧ claim30)) ∧ ((claim31 ∧ claim32) ∧ (claim33 ∧ (claim34 ∧ claim35)))))) :=
  ⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, ⟨check7, check8⟩⟩⟩⟩, ⟨⟨⟨check9, check10⟩, ⟨check11, check12⟩⟩, ⟨⟨check13, check14⟩, ⟨check15, ⟨check16, check17⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check18, check19⟩, ⟨check20, check21⟩⟩, ⟨⟨check22, check23⟩, ⟨check24, ⟨check25, check26⟩⟩⟩⟩, ⟨⟨⟨check27, check28⟩, ⟨check29, check30⟩⟩, ⟨⟨check31, check32⟩, ⟨check33, ⟨check34, check35⟩⟩⟩⟩⟩⟩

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
