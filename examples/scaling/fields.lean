-- Endpoint arithmetic for the compiled intervals. Law enumeration,
-- corner construction, planning and external sample coverage are external.
import PhysicsCAS.Scaling

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ¬ ∃ c : ℝ, (17/8 : ℝ) ≤ c ∧ c ≤ (13/12 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  exact Scaling.clash (by norm_num)

def claim1 : Prop :=
  ¬ ∃ c : ℝ, (9/8 : ℝ) ≤ c ∧ c ≤ (1/12 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  exact Scaling.clash (by norm_num)

def claim2 : Prop :=
  ¬ ∃ c : ℝ, (13/5 : ℝ) ≤ c ∧ c ≤ (17/15 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  exact Scaling.clash (by norm_num)

def claim3 : Prop :=
  ¬ ∃ c : ℝ, (225/136 : ℝ) ≤ c ∧ c ≤ (25/156 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  exact Scaling.clash (by norm_num)

def claim4 : Prop :=
  ¬ ∃ c : ℝ, (3/5 : ℝ) ≤ c ∧ c ≤ (1/5 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  exact Scaling.clash (by norm_num)

def claim5 : Prop :=
  ¬ ∃ c : ℝ, (4401/2312 : ℝ) ≤ c ∧ c ≤ (469/2028 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  exact Scaling.clash (by norm_num)

def claim6 : Prop :=
  ¬ ∃ c : ℝ, (153/64 : ℝ) ≤ c ∧ c ≤ (13/144 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  exact Scaling.clash (by norm_num)

def claim7 : Prop :=
  ¬ ∃ c : ℝ, (255/64 : ℝ) ≤ c ∧ c ≤ (65/144 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  exact Scaling.clash (by norm_num)

def claim8 : Prop :=
  ¬ ∃ c : ℝ, (15/17 : ℝ) ≤ c ∧ c ≤ (5/13 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  exact Scaling.clash (by norm_num)

def claim9 : Prop :=
  ¬ ∃ c : ℝ, (169/60 : ℝ) ≤ c ∧ c ≤ (841/420 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  exact Scaling.clash (by norm_num)

def claim10 : Prop :=
  ¬ ∃ c : ℝ, (225/64 : ℝ) ≤ c ∧ c ≤ (25/144 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  exact Scaling.clash (by norm_num)

def claim11 : Prop :=
  ¬ ∃ c : ℝ, (135/64 : ℝ) ≤ c ∧ c ≤ (5/144 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  exact Scaling.clash (by norm_num)

def claim12 : Prop :=
  ¬ ∃ c : ℝ, (1467/1445 : ℝ) ≤ c ∧ c ≤ (469/845 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  exact Scaling.clash (by norm_num)

def claim13 : Prop :=
  ¬ ∃ c : ℝ, (51/40 : ℝ) ≤ c ∧ c ≤ (13/60 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  exact Scaling.clash (by norm_num)

def claim14 : Prop :=
  ¬ ∃ c : ℝ, (4401/1088 : ℝ) ≤ c ∧ c ≤ (469/1872 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  exact Scaling.clash (by norm_num)

def claim15 : Prop :=
  ¬ ∃ c : ℝ, (2601/512 : ℝ) ≤ c ∧ c ≤ (169/1728 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  exact Scaling.clash (by norm_num)

def claim16 : Prop :=
  ¬ ∃ c : ℝ, (3375/1088 : ℝ) ≤ c ∧ c ≤ (125/1872 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  exact Scaling.clash (by norm_num)

def claim17 : Prop :=
  ¬ ∃ c : ℝ, (4335/512 : ℝ) ≤ c ∧ c ≤ (845/1728 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  exact Scaling.clash (by norm_num)

def claim18 : Prop :=
  ¬ ∃ c : ℝ, (15/8 : ℝ) ≤ c ∧ c ≤ (5/12 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  exact Scaling.clash (by norm_num)

def claim19 : Prop :=
  ¬ ∃ c : ℝ, (4913/960 : ℝ) ≤ c ∧ c ≤ (24389/8400 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  exact Scaling.clash (by norm_num)

def claim20 : Prop :=
  ¬ ∃ c : ℝ, (3825/512 : ℝ) ≤ c ∧ c ≤ (325/1728 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  exact Scaling.clash (by norm_num)

def claim21 : Prop :=
  ¬ ∃ c : ℝ, (66015/18496 : ℝ) ≤ c ∧ c ≤ (2345/24336 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  exact Scaling.clash (by norm_num)

def claim22 : Prop :=
  ¬ ∃ c : ℝ, (17/25 : ℝ) ≤ c ∧ c ≤ (13/25 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  exact Scaling.clash (by norm_num)

def claim23 : Prop :=
  ¬ ∃ c : ℝ, (2295/512 : ℝ) ≤ c ∧ c ≤ (65/1728 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  exact Scaling.clash (by norm_num)

def claim24 : Prop :=
  ¬ ∃ c : ℝ, (1467/680 : ℝ) ≤ c ∧ c ≤ (469/780 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  exact Scaling.clash (by norm_num)

def claim25 : Prop :=
  ¬ ∃ c : ℝ, (867/320 : ℝ) ≤ c ∧ c ≤ (169/720 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  exact Scaling.clash (by norm_num)

def claim26 : Prop :=
  ¬ ∃ c : ℝ, (4401/512 : ℝ) ≤ c ∧ c ≤ (469/1728 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  exact Scaling.clash (by norm_num)

def claim27 : Prop :=
  ¬ ∃ c : ℝ, (3375/512 : ℝ) ≤ c ∧ c ≤ (125/1728 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  exact Scaling.clash (by norm_num)

def claim28 : Prop :=
  ¬ ∃ c : ℝ, (469/325 : ℝ) ≤ c ∧ c ≤ (489/425 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  exact Scaling.clash (by norm_num)

def claim29 : Prop :=
  ¬ ∃ c : ℝ, (66015/8704 : ℝ) ≤ c ∧ c ≤ (2345/22464 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  exact Scaling.clash (by norm_num)

def claim30 : Prop :=
  ¬ ∃ c : ℝ, (1467/320 : ℝ) ≤ c ∧ c ≤ (469/720 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  exact Scaling.clash (by norm_num)

def claim31 : Prop :=
  0 ≤ (1 : ℝ) ∧
  (1 : ℝ) ≤ (1 : ℝ) ∧
  (1 : ℝ) ≤ (1 : ℝ) ∧
  (1 : ℝ) ≤ (1 : ℝ) ∧
  (1 : ℝ) ≤ (1 : ℝ) ∧
  (1 : ℝ) ≤ (1 : ℝ) ∧
  (1 : ℝ) ≤ (1 : ℝ) ∧
  (1 : ℝ) ≤ (1 : ℝ) ∧
  (1 : ℝ) ≤ (1 : ℝ) ∧
  (1 : ℝ) ≤ (1 : ℝ)

private theorem check31 : claim31 := by
  unfold claim31
  norm_num

theorem constraints : (((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ claim7))) ∧ (((claim8 ∧ claim9) ∧ (claim10 ∧ claim11)) ∧ ((claim12 ∧ claim13) ∧ (claim14 ∧ claim15)))) ∧ ((((claim16 ∧ claim17) ∧ (claim18 ∧ claim19)) ∧ ((claim20 ∧ claim21) ∧ (claim22 ∧ claim23))) ∧ (((claim24 ∧ claim25) ∧ (claim26 ∧ claim27)) ∧ ((claim28 ∧ claim29) ∧ (claim30 ∧ claim31))))) :=
  ⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, check7⟩⟩⟩, ⟨⟨⟨check8, check9⟩, ⟨check10, check11⟩⟩, ⟨⟨check12, check13⟩, ⟨check14, check15⟩⟩⟩⟩, ⟨⟨⟨⟨check16, check17⟩, ⟨check18, check19⟩⟩, ⟨⟨check20, check21⟩, ⟨check22, check23⟩⟩⟩, ⟨⟨⟨check24, check25⟩, ⟨check26, check27⟩⟩, ⟨⟨check28, check29⟩, ⟨check30, check31⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Scaling.rising
#print axioms Scaling.corner
#print axioms Scaling.realize
#print axioms Scaling.clash
#print axioms Scaling.common
