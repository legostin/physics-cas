-- Enumeration, the coordinate map, Smith factors and spectral reduction are external.
-- Check the relations, lost angles, Gram identities and quartic departure coefficient.
import PhysicsCAS.Valley

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

def claim0 : Prop :=
  4≤8 ∧ 8%2=0

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  2+6=8

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  ((1:ℚ)*(2:ℚ)+(-1:ℚ)*(1:ℚ)+(-1:ℚ)*(1:ℚ))=0 ∧
  ((-1:ℚ)*(1:ℚ)+(-1:ℚ)*(-1:ℚ))=0

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  ((-3:ℚ)*(1:ℚ)+(3:ℚ)*(1:ℚ))=0 ∧
  ((2:ℚ)*(3:ℚ)+(-3:ℚ)*(1:ℚ)+(3:ℚ)*(-1:ℚ))=0

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  ((-3:ℚ)*(2:ℚ)+(6:ℚ)*(1:ℚ))=0 ∧
  ((-2:ℚ)*(3:ℚ)+(6:ℚ)*(1:ℚ))=0

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  ((-3:ℚ)*(1/6:ℚ))=(-1:ℚ)+(1/2:ℚ)

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  0<(1/2:ℚ) ∧ (1/2:ℚ)<1

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  ((0:ℚ))=(0:ℚ)+(0:ℚ)

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  ((-2:ℚ)*(1/4:ℚ))=(-1:ℚ)+(1/2:ℚ)

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

def claim9 : Prop :=
  0<(2:ℚ) ∧
  0<(2/3:ℚ) ∧
  0<(1/3:ℚ) ∧
  0<(7:ℚ)

private theorem check9 : claim9 := by
  unfold claim9
  decide +kernel

def claim10 : Prop :=
  (1:ℚ)-(0:ℚ)=(1:ℚ) ∧ |(1:ℚ)|-|(0:ℚ)|=(1:ℚ) ∧
  (0:ℚ)-(0:ℚ)=(0:ℚ) ∧ |(0:ℚ)|-|(0:ℚ)|=(0:ℚ) ∧
  (-1:ℚ)-(0:ℚ)=(-1:ℚ) ∧ |(-1:ℚ)|-|(0:ℚ)|=(1:ℚ) ∧
  (0:ℚ)-(1:ℚ)=(-1:ℚ) ∧ |(0:ℚ)|-|(1:ℚ)|=(-1:ℚ)

private theorem check10 : claim10 := by
  unfold claim10
  decide +kernel

def claim11 : Prop :=
  0<(14/51:ℚ) ∧ (14/51:ℚ)*((1:ℚ)*(1:ℚ)/(2:ℚ)+(-1:ℚ)*(-1:ℚ)/(1/3:ℚ)+(-1:ℚ)*(-1:ℚ)/(7:ℚ))=1 ∧
  (14/51:ℚ)*((1:ℚ)*(1:ℚ)/(2:ℚ)+(1:ℚ)*(1:ℚ)/(1/3:ℚ)+(-1:ℚ)*(-1:ℚ)/(7:ℚ))=(1:ℚ) ∧ (1:ℚ)≤1

private theorem check11 : claim11 := by
  unfold claim11
  decide +kernel

def claim12 : Prop :=
  (1:ℚ)-(-1:ℚ)=(2:ℚ) ∧ |(1:ℚ)|-|(-1:ℚ)|=(0:ℚ) ∧
  (-2:ℚ)-(1:ℚ)=(-3:ℚ) ∧ |(-2:ℚ)|-|(1:ℚ)|=(1:ℚ) ∧
  (1:ℚ)-(-2:ℚ)=(3:ℚ) ∧ |(1:ℚ)|-|(-2:ℚ)|=(-1:ℚ)

private theorem check12 : claim12 := by
  unfold claim12
  decide +kernel

def claim13 : Prop :=
  0<(7/240:ℚ) ∧ (7/240:ℚ)*((2:ℚ)*(2:ℚ)/(2/3:ℚ)+(-3:ℚ)*(-3:ℚ)/(1/3:ℚ)+(3:ℚ)*(3:ℚ)/(7:ℚ))=1 ∧
  (7/240:ℚ)*((1:ℚ)*(1:ℚ)/(1/3:ℚ)+(-1:ℚ)*(-1:ℚ)/(7:ℚ))=(11/120:ℚ) ∧ (11/120:ℚ)≤1

private theorem check13 : claim13 := by
  unfold claim13
  decide +kernel

def claim14 : Prop :=
  0<(7/57:ℚ) ∧ (7/57:ℚ)≤1 ∧ 1≤(251/120:ℚ)

private theorem check14 : claim14 := by
  unfold claim14
  decide +kernel

def claim15 : Prop :=
  (14/51:ℚ)*((1:ℚ)*(1:ℚ)/(2:ℚ)+(-1:ℚ)*(-1:ℚ)/(1/3:ℚ)+(-1:ℚ)*(-1:ℚ)/(7:ℚ))=(1:ℚ) ∧
  ((1:ℚ)*(17/7:ℚ)+(40/17:ℚ)*(-17/28:ℚ))=1

private theorem check15 : claim15 := by
  unfold claim15
  decide +kernel

def claim16 : Prop :=
  (14/51:ℚ)*((-1:ℚ)*(-3:ℚ)/(1/3:ℚ)+(-1:ℚ)*(3:ℚ)/(7:ℚ))=(40/17:ℚ) ∧
  ((1:ℚ)*(-40/7:ℚ)+(40/17:ℚ)*(17/7:ℚ))=0

private theorem check16 : claim16 := by
  unfold claim16
  decide +kernel

def claim17 : Prop :=
  (7/57:ℚ)*(|(17/7:ℚ)|+|(-40/7:ℚ)|)≤1

private theorem check17 : claim17 := by
  unfold claim17
  decide +kernel

def claim18 : Prop :=
  (7/240:ℚ)*((-3:ℚ)*(-1:ℚ)/(1/3:ℚ)+(3:ℚ)*(-1:ℚ)/(7:ℚ))=(1/4:ℚ) ∧
  ((1/4:ℚ)*(17/7:ℚ)+(1:ℚ)*(-17/28:ℚ))=0

private theorem check18 : claim18 := by
  unfold claim18
  decide +kernel

def claim19 : Prop :=
  (7/240:ℚ)*((2:ℚ)*(2:ℚ)/(2/3:ℚ)+(-3:ℚ)*(-3:ℚ)/(1/3:ℚ)+(3:ℚ)*(3:ℚ)/(7:ℚ))=(1:ℚ) ∧
  ((1/4:ℚ)*(-40/7:ℚ)+(1:ℚ)*(17/7:ℚ))=1

private theorem check19 : claim19 := by
  unfold claim19
  decide +kernel

def claim20 : Prop :=
  (7/57:ℚ)*(|(-17/28:ℚ)|+|(17/7:ℚ)|)≤1

private theorem check20 : claim20 := by
  unfold claim20
  decide +kernel

def claim21 : Prop :=
  1+((1:ℚ)+(11/120:ℚ))≤(251/120:ℚ) ∧ 2≤(251/120:ℚ)

private theorem check21 : claim21 := by
  unfold claim21
  decide +kernel

def claim22 : Prop :=
  ((2:ℚ)*(2:ℚ)*(2:ℚ)+(1:ℚ)*(1:ℚ)*(1/3:ℚ)+(1:ℚ)*(1:ℚ)*(7:ℚ))=(46/3:ℚ)

private theorem check22 : claim22 := by
  unfold claim22
  decide +kernel

def claim23 : Prop :=
  ((1:ℚ)*(1:ℚ)*(1/3:ℚ)+(1:ℚ)*(-1:ℚ)*(7:ℚ))=(-20/3:ℚ)

private theorem check23 : claim23 := by
  unfold claim23
  decide +kernel

def claim24 : Prop :=
  ((1:ℚ)*(1:ℚ)*(1/3:ℚ)+(-1:ℚ)*(1:ℚ)*(7:ℚ))=(-20/3:ℚ)

private theorem check24 : claim24 := by
  unfold claim24
  decide +kernel

def claim25 : Prop :=
  ((3:ℚ)*(3:ℚ)*(2/3:ℚ)+(1:ℚ)*(1:ℚ)*(1/3:ℚ)+(-1:ℚ)*(-1:ℚ)*(7:ℚ))=(40/3:ℚ)

private theorem check25 : claim25 := by
  unfold claim25
  decide +kernel

def claim26 : Prop :=
  ((2:ℚ)*(1:ℚ))=(2:ℚ)

private theorem check26 : claim26 := by
  unfold claim26
  decide +kernel

def claim27 : Prop :=
  ((3:ℚ)*(-1:ℚ))=(-3:ℚ)

private theorem check27 : claim27 := by
  unfold claim27
  decide +kernel

def claim28 : Prop :=
  ((1:ℚ)*(1:ℚ)+(1:ℚ)*(-1:ℚ))=(0:ℚ)

private theorem check28 : claim28 := by
  unfold claim28
  decide +kernel

def claim29 : Prop :=
  ((1:ℚ)*(1:ℚ)+(-1:ℚ)*(-1:ℚ))=(2:ℚ)

private theorem check29 : claim29 := by
  unfold claim29
  decide +kernel

def claim30 : Prop :=
  ((2:ℚ)*(2:ℚ)^2+(2/3:ℚ)*(-3:ℚ)^2+(1/3:ℚ)*(0:ℚ)^2+(7:ℚ)*(2:ℚ)^2)=(42:ℚ)

private theorem check30 : claim30 := by
  unfold claim30
  decide +kernel

def claim31 : Prop :=
  ((2:ℚ)*(2:ℚ)^4+(2/3:ℚ)*(-3:ℚ)^4+(1/3:ℚ)*(0:ℚ)^4+(7:ℚ)*(2:ℚ)^4)=(198:ℚ)

private theorem check31 : claim31 := by
  unfold claim31
  decide +kernel

def claim32 : Prop :=
  (14/51:ℚ)*((1:ℚ)*(2:ℚ)^2+(1:ℚ)*(0:ℚ)^2+(-1:ℚ)*(2:ℚ)^2)^2=(0:ℚ)

private theorem check32 : claim32 := by
  unfold claim32
  decide +kernel

def claim33 : Prop :=
  (7/240:ℚ)*((1:ℚ)*(0:ℚ)^2+(-1:ℚ)*(2:ℚ)^2)^2=(7/15:ℚ)

private theorem check33 : claim33 := by
  unfold claim33
  decide +kernel

def claim34 : Prop :=
  (42:ℚ)^2=8*(441/20:ℚ)*((2:ℚ)+(2/3:ℚ)+(1/3:ℚ)+(7:ℚ)) ∧
  (198:ℚ)+((0:ℚ)+(7/15:ℚ))=8*(2977/120:ℚ) ∧
  0<(441/20:ℚ) ∧ (441/20:ℚ)≤(2977/120:ℚ)

private theorem check34 : claim34 := by
  unfold claim34
  decide +kernel

theorem constraints : (((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ claim7))) ∧ (((claim8 ∧ claim9) ∧ (claim10 ∧ claim11)) ∧ ((claim12 ∧ claim13) ∧ (claim14 ∧ (claim15 ∧ claim16))))) ∧ ((((claim17 ∧ claim18) ∧ (claim19 ∧ claim20)) ∧ ((claim21 ∧ claim22) ∧ (claim23 ∧ (claim24 ∧ claim25)))) ∧ (((claim26 ∧ claim27) ∧ (claim28 ∧ claim29)) ∧ ((claim30 ∧ claim31) ∧ (claim32 ∧ (claim33 ∧ claim34)))))) :=
  ⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, check7⟩⟩⟩, ⟨⟨⟨check8, check9⟩, ⟨check10, check11⟩⟩, ⟨⟨check12, check13⟩, ⟨check14, ⟨check15, check16⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check17, check18⟩, ⟨check19, check20⟩⟩, ⟨⟨check21, check22⟩, ⟨check23, ⟨check24, check25⟩⟩⟩⟩, ⟨⟨⟨check26, check27⟩, ⟨check28, check29⟩⟩, ⟨⟨check30, check31⟩, ⟨check32, ⟨check33, check34⟩⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms ValleyLaw.cubic
#print axioms ValleyLaw.cancel
#print axioms ValleyLaw.translate
#print axioms ValleyLaw.generate
#print axioms ValleyLaw.obstruction
#print axioms ValleyLaw.split
#print axioms ValleyLaw.parity
#print axioms ValleyLaw.diagonal
#print axioms ValleyLaw.kernel
#print axioms ValleyLaw.gap
#print axioms ValleyLaw.bend
#print axioms ValleyLaw.contrast
#print axioms ValleyLaw.tangent
