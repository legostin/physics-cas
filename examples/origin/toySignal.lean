-- Cuts, extrema and witnesses for the models listed in examples.
-- Action grammar, coverage, input calibration and interpretation are external.
import PhysicsCAS.Origin

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  0 < (3 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  (3 : ℝ) = 2 * (1 : ℝ) + (1 : ℝ) ^ 2

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  ∀ z : ℝ, (-1 : ℝ) * z ≤ (0 : ℝ) → (0 : ℝ) ≤ z

private theorem check2 : claim2 := by
  unfold claim2
  intro z h0
  linarith

def claim3 : Prop :=
  (-1 : ℝ) * (0 : ℝ) ≤ (0 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  (1 : ℝ) * (0 : ℝ) ≤ (1 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  (-1/3 : ℝ) * (0 : ℝ) < (1 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  (0 : ℝ) * (0 : ℝ) ≤ (0 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (-1/12 : ℝ) * (0 : ℝ) ≤ (1/4 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  ∀ z : ℝ, (1 : ℝ) * z ≤ (1 : ℝ) → z ≤ (1 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  intro z h0
  linarith

def claim9 : Prop :=
  (-1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  (-1/3 : ℝ) * (1 : ℝ) < (1 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (-1/12 : ℝ) * (1 : ℝ) ≤ (1/4 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  (-1 : ℝ) * (1/2 : ℝ) ≤ (0 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  (1 : ℝ) * (1/2 : ℝ) ≤ (1 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  (-1/3 : ℝ) * (1/2 : ℝ) < (1 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  (0 : ℝ) * (1/2 : ℝ) ≤ (0 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  (-1/12 : ℝ) * (1/2 : ℝ) ≤ (1/4 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  0 < 1 + (1/3 : ℝ)*(0 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  (0 : ℝ)*(0 : ℝ) = (0 : ℝ) * (1+(1/3 : ℝ)*(0 : ℝ))

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  0 < 1 + (1/3 : ℝ)*(1 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  (0 : ℝ)*(1 : ℝ) = (0 : ℝ) * (1+(1/3 : ℝ)*(1 : ℝ))

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  (-1 : ℝ) * (0 : ℝ) < (1 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  (-2/3 : ℝ) * (0 : ℝ) ≤ (0 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  (1/2 : ℝ) * (0 : ℝ) ≤ (1/4 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  ∀ z : ℝ, (1/2 : ℝ) * z ≤ (1/4 : ℝ) → z ≤ (1/2 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  intro z h0
  linarith

def claim27 : Prop :=
  (-1 : ℝ) * (1/2 : ℝ) < (1 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  norm_num

def claim28 : Prop :=
  (-2/3 : ℝ) * (1/2 : ℝ) ≤ (0 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  (1/2 : ℝ) * (1/2 : ℝ) ≤ (1/4 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  norm_num

def claim30 : Prop :=
  (-1 : ℝ) * (1/4 : ℝ) ≤ (0 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  (1 : ℝ) * (1/4 : ℝ) ≤ (1 : ℝ)

private theorem check31 : claim31 := by
  unfold claim31
  norm_num

def claim32 : Prop :=
  (-1 : ℝ) * (1/4 : ℝ) < (1 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  norm_num

def claim33 : Prop :=
  (-1/3 : ℝ) * (1/4 : ℝ) < (1 : ℝ)

private theorem check33 : claim33 := by
  unfold claim33
  norm_num

def claim34 : Prop :=
  (-2/3 : ℝ) * (1/4 : ℝ) ≤ (0 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  norm_num

def claim35 : Prop :=
  (1/2 : ℝ) * (1/4 : ℝ) ≤ (1/4 : ℝ)

private theorem check35 : claim35 := by
  unfold claim35
  norm_num

def claim36 : Prop :=
  (-2/3 : ℝ)*(0 : ℝ) = (0 : ℝ) * (1+(1/3 : ℝ)*(0 : ℝ))

private theorem check36 : claim36 := by
  unfold claim36
  norm_num

def claim37 : Prop :=
  0 < 1 + (1/3 : ℝ)*(1/2 : ℝ)

private theorem check37 : claim37 := by
  unfold claim37
  norm_num

def claim38 : Prop :=
  (-2/3 : ℝ)*(1/2 : ℝ) = (-2/7 : ℝ) * (1+(1/3 : ℝ)*(1/2 : ℝ))

private theorem check38 : claim38 := by
  unfold claim38
  norm_num

def claim39 : Prop :=
  ∀ z : ℝ, (-1 : ℝ) * z ≤ (0 : ℝ) → (1/15 : ℝ) * z ≤ (-1/5 : ℝ) → False

private theorem check39 : claim39 := by
  unfold claim39
  intro z h0 h1
  linarith

def claim40 : Prop :=
  ∀ z : ℝ, (-3/5 : ℝ) * z ≤ (-1/5 : ℝ) → (1/3 : ℝ) ≤ z

private theorem check40 : claim40 := by
  unfold claim40
  intro z h0
  linarith

def claim41 : Prop :=
  (-1 : ℝ) * (1/3 : ℝ) ≤ (0 : ℝ)

private theorem check41 : claim41 := by
  unfold claim41
  norm_num

def claim42 : Prop :=
  (1 : ℝ) * (1/3 : ℝ) ≤ (1 : ℝ)

private theorem check42 : claim42 := by
  unfold claim42
  norm_num

def claim43 : Prop :=
  (-1 : ℝ) * (1/3 : ℝ) < (1 : ℝ)

private theorem check43 : claim43 := by
  unfold claim43
  norm_num

def claim44 : Prop :=
  (-1/3 : ℝ) * (1/3 : ℝ) < (1 : ℝ)

private theorem check44 : claim44 := by
  unfold claim44
  norm_num

def claim45 : Prop :=
  (-2/3 : ℝ) * (1/3 : ℝ) ≤ (0 : ℝ)

private theorem check45 : claim45 := by
  unfold claim45
  norm_num

def claim46 : Prop :=
  (1/2 : ℝ) * (1/3 : ℝ) ≤ (1/4 : ℝ)

private theorem check46 : claim46 := by
  unfold claim46
  norm_num

def claim47 : Prop :=
  (3/5 : ℝ) * (1/3 : ℝ) ≤ (1/5 : ℝ)

private theorem check47 : claim47 := by
  unfold claim47
  norm_num

def claim48 : Prop :=
  (-3/5 : ℝ) * (1/3 : ℝ) ≤ (-1/5 : ℝ)

private theorem check48 : claim48 := by
  unfold claim48
  norm_num

def claim49 : Prop :=
  ∀ z : ℝ, (3/5 : ℝ) * z ≤ (1/5 : ℝ) → z ≤ (1/3 : ℝ)

private theorem check49 : claim49 := by
  unfold claim49
  intro z h0
  linarith

def claim50 : Prop :=
  0 < 1 + (1/3 : ℝ)*(1/3 : ℝ)

private theorem check50 : claim50 := by
  unfold claim50
  norm_num

def claim51 : Prop :=
  (-2/3 : ℝ)*(1/3 : ℝ) = (-1/5 : ℝ) * (1+(1/3 : ℝ)*(1/3 : ℝ))

private theorem check51 : claim51 := by
  unfold claim51
  norm_num

theorem constraints : (((((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ ((claim9 ∧ claim10) ∧ (claim11 ∧ claim12)))) ∧ (((claim13 ∧ (claim14 ∧ claim15)) ∧ (claim16 ∧ (claim17 ∧ claim18))) ∧ ((claim19 ∧ (claim20 ∧ claim21)) ∧ ((claim22 ∧ claim23) ∧ (claim24 ∧ claim25))))) ∧ ((((claim26 ∧ (claim27 ∧ claim28)) ∧ (claim29 ∧ (claim30 ∧ claim31))) ∧ ((claim32 ∧ (claim33 ∧ claim34)) ∧ ((claim35 ∧ claim36) ∧ (claim37 ∧ claim38)))) ∧ (((claim39 ∧ (claim40 ∧ claim41)) ∧ (claim42 ∧ (claim43 ∧ claim44))) ∧ ((claim45 ∧ (claim46 ∧ claim47)) ∧ ((claim48 ∧ claim49) ∧ (claim50 ∧ claim51)))))) :=
  ⟨⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨⟨check9, check10⟩, ⟨check11, check12⟩⟩⟩⟩, ⟨⟨⟨check13, ⟨check14, check15⟩⟩, ⟨check16, ⟨check17, check18⟩⟩⟩, ⟨⟨check19, ⟨check20, check21⟩⟩, ⟨⟨check22, check23⟩, ⟨check24, check25⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check26, ⟨check27, check28⟩⟩, ⟨check29, ⟨check30, check31⟩⟩⟩, ⟨⟨check32, ⟨check33, check34⟩⟩, ⟨⟨check35, check36⟩, ⟨check37, check38⟩⟩⟩⟩, ⟨⟨⟨check39, ⟨check40, check41⟩⟩, ⟨check42, ⟨check43, check44⟩⟩⟩, ⟨⟨check45, ⟨check46, check47⟩⟩, ⟨⟨check48, check49⟩, ⟨check50, check51⟩⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms OriginLaw.kinetic
#print axioms OriginLaw.ratio
#print axioms OriginLaw.band
#print axioms OriginLaw.monotone
#print axioms OriginLaw.gap
#print axioms OriginLaw.envelope
#print axioms OriginLaw.obstruction
#print axioms OriginLaw.common
#print axioms OriginLaw.full
#print axioms OriginLaw.suppressed
