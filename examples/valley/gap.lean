-- Enumeration, the coordinate map, Smith factors and spectral reduction are external.
-- Check the relations, lost angles, Gram identities and quartic departure coefficient.
import PhysicsCAS.Valley

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

def claim0 : Prop :=
  4≤6 ∧ 6%2=0

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  4+12=16

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  ((0:ℚ))=0 ∧
  ((0:ℚ))=0 ∧
  ((2:ℚ)*(-1:ℚ)+(1:ℚ)*(2:ℚ))=0 ∧
  ((2:ℚ)*(1:ℚ)+(-1:ℚ)*(2:ℚ))=0

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  ((1:ℚ)*(-1:ℚ)+(-1:ℚ)*(-1:ℚ))=0 ∧
  ((-1:ℚ)*(-1:ℚ)+(-1:ℚ)*(-1:ℚ)+(-1:ℚ)*(2:ℚ))=0 ∧
  ((-1:ℚ)*(-1:ℚ)+(1:ℚ)*(-1:ℚ))=0 ∧
  ((1:ℚ)*(-1:ℚ)+(1:ℚ)*(1:ℚ))=0

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  ((1:ℚ)*(-1:ℚ)+(-1:ℚ)*(1:ℚ)+(1:ℚ)*(2:ℚ))=0

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  ((1:ℚ)*(-1:ℚ)+(1:ℚ)*(-1:ℚ)+(1:ℚ)*(2:ℚ))=0

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  ((2:ℚ)*(-1:ℚ)+(-2:ℚ)*(-1:ℚ))=0 ∧
  ((-2:ℚ)*(1:ℚ)+(1:ℚ)*(2:ℚ))=0

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  ((-2:ℚ)*(-1:ℚ)+(-1:ℚ)*(2:ℚ))=0

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  ((2:ℚ)*(-1:ℚ)+(2:ℚ)*(1:ℚ))=0

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

def claim9 : Prop :=
  ((1:ℚ)*(1/2:ℚ))=(0:ℚ)+(1/2:ℚ)

private theorem check9 : claim9 := by
  unfold claim9
  decide +kernel

def claim10 : Prop :=
  0<(1/2:ℚ) ∧ (1/2:ℚ)<1

private theorem check10 : claim10 := by
  unfold claim10
  decide +kernel

def claim11 : Prop :=
  ((2:ℚ)*(1/2:ℚ))=(1:ℚ)+(0:ℚ)

private theorem check11 : claim11 := by
  unfold claim11
  decide +kernel

def claim12 : Prop :=
  ((0:ℚ))=(0:ℚ)+(0:ℚ)

private theorem check12 : claim12 := by
  unfold claim12
  decide +kernel

def claim13 : Prop :=
  0<(1:ℚ) ∧
  0<(1:ℚ) ∧
  0<(1:ℚ) ∧
  0<(1:ℚ) ∧
  0<(1:ℚ) ∧
  0<(1:ℚ) ∧
  0<(1:ℚ) ∧
  0<(1:ℚ)

private theorem check13 : claim13 := by
  unfold claim13
  decide +kernel

def claim14 : Prop :=
  (0:ℚ)-(0:ℚ)=(0:ℚ) ∧ |(0:ℚ)|-|(0:ℚ)|=(0:ℚ) ∧
  (0:ℚ)-(0:ℚ)=(0:ℚ) ∧ |(0:ℚ)|-|(0:ℚ)|=(0:ℚ) ∧
  (0:ℚ)-(0:ℚ)=(0:ℚ) ∧ |(0:ℚ)|-|(0:ℚ)|=(0:ℚ) ∧
  (1:ℚ)-(-1:ℚ)=(2:ℚ) ∧ |(1:ℚ)|-|(-1:ℚ)|=(0:ℚ) ∧
  (0:ℚ)-(0:ℚ)=(0:ℚ) ∧ |(0:ℚ)|-|(0:ℚ)|=(0:ℚ) ∧
  (0:ℚ)-(0:ℚ)=(0:ℚ) ∧ |(0:ℚ)|-|(0:ℚ)|=(0:ℚ) ∧
  (1:ℚ)-(0:ℚ)=(1:ℚ) ∧ |(1:ℚ)|-|(0:ℚ)|=(1:ℚ) ∧
  (0:ℚ)-(1:ℚ)=(-1:ℚ) ∧ |(0:ℚ)|-|(1:ℚ)|=(-1:ℚ)

private theorem check14 : claim14 := by
  unfold claim14
  decide +kernel

def claim15 : Prop :=
  0<(1/6:ℚ) ∧ (1/6:ℚ)*((2:ℚ)*(2:ℚ)/(1:ℚ)+(1:ℚ)*(1:ℚ)/(1:ℚ)+(-1:ℚ)*(-1:ℚ)/(1:ℚ))=1 ∧
  (1/6:ℚ)*((1:ℚ)*(1:ℚ)/(1:ℚ)+(-1:ℚ)*(-1:ℚ)/(1:ℚ))=(1/3:ℚ) ∧ (1/3:ℚ)≤1

private theorem check15 : claim15 := by
  unfold claim15
  decide +kernel

def claim16 : Prop :=
  (0:ℚ)-(-1:ℚ)=(1:ℚ) ∧ |(0:ℚ)|-|(-1:ℚ)|=(-1:ℚ)

private theorem check16 : claim16 := by
  unfold claim16
  decide +kernel

def claim17 : Prop :=
  0<(1/6:ℚ) ∧ (1/6:ℚ)*((2:ℚ)*(2:ℚ)/(1:ℚ)+(1:ℚ)*(1:ℚ)/(1:ℚ)+(1:ℚ)*(1:ℚ)/(1:ℚ))=1

private theorem check17 : claim17 := by
  unfold claim17
  decide +kernel

def claim18 : Prop :=
  (-1:ℚ)-(0:ℚ)=(-1:ℚ) ∧ |(-1:ℚ)|-|(0:ℚ)|=(1:ℚ) ∧
  (-1:ℚ)-(0:ℚ)=(-1:ℚ) ∧ |(-1:ℚ)|-|(0:ℚ)|=(1:ℚ)

private theorem check18 : claim18 := by
  unfold claim18
  decide +kernel

def claim19 : Prop :=
  0<(1/5:ℚ) ∧ (1/5:ℚ)*((1:ℚ)*(1:ℚ)/(1:ℚ)+(-1:ℚ)*(-1:ℚ)/(1:ℚ)+(-1:ℚ)*(-1:ℚ)/(1:ℚ)+(1:ℚ)*(1:ℚ)/(1:ℚ)+(-1:ℚ)*(-1:ℚ)/(1:ℚ))=1 ∧
  (1/5:ℚ)*((1:ℚ)*(1:ℚ)/(1:ℚ)+(1:ℚ)*(1:ℚ)/(1:ℚ)+(1:ℚ)*(1:ℚ)/(1:ℚ)+(-1:ℚ)*(-1:ℚ)/(1:ℚ)+(-1:ℚ)*(-1:ℚ)/(1:ℚ))=(1:ℚ) ∧ (1:ℚ)≤1

private theorem check19 : claim19 := by
  unfold claim19
  decide +kernel

def claim20 : Prop :=
  0<(17/24:ℚ) ∧ (17/24:ℚ)≤1 ∧ 1≤(5:ℚ)

private theorem check20 : claim20 := by
  unfold claim20
  decide +kernel

def claim21 : Prop :=
  (1/6:ℚ)*((2:ℚ)*(2:ℚ)/(1:ℚ)+(1:ℚ)*(1:ℚ)/(1:ℚ)+(-1:ℚ)*(-1:ℚ)/(1:ℚ))=(1:ℚ) ∧
  ((1:ℚ)*(18/17:ℚ)+(1/6:ℚ)*(-3/17:ℚ)+(-1/6:ℚ)*(3/17:ℚ))=1

private theorem check21 : claim21 := by
  unfold claim21
  decide +kernel

def claim22 : Prop :=
  (1/6:ℚ)*((1:ℚ)*(1:ℚ)/(1:ℚ))=(1/6:ℚ) ∧
  ((1:ℚ)*(-3/17:ℚ)+(1/6:ℚ)*(18/17:ℚ))=0

private theorem check22 : claim22 := by
  unfold claim22
  decide +kernel

def claim23 : Prop :=
  (1/6:ℚ)*((0:ℚ))=(0:ℚ) ∧
  ((1/6:ℚ)*(-3/17:ℚ)+(-1/6:ℚ)*(-3/17:ℚ))=0

private theorem check23 : claim23 := by
  unfold claim23
  decide +kernel

def claim24 : Prop :=
  (1/6:ℚ)*((-1:ℚ)*(1:ℚ)/(1:ℚ))=(-1/6:ℚ) ∧
  ((1:ℚ)*(3/17:ℚ)+(-1/6:ℚ)*(18/17:ℚ))=0

private theorem check24 : claim24 := by
  unfold claim24
  decide +kernel

def claim25 : Prop :=
  (17/24:ℚ)*(|(18/17:ℚ)|+|(-3/17:ℚ)|+|(0:ℚ)|+|(3/17:ℚ)|)≤1

private theorem check25 : claim25 := by
  unfold claim25
  decide +kernel

def claim26 : Prop :=
  ((1/6:ℚ)*(18/17:ℚ)+(1:ℚ)*(-3/17:ℚ))=0

private theorem check26 : claim26 := by
  unfold claim26
  decide +kernel

def claim27 : Prop :=
  (1/6:ℚ)*((2:ℚ)*(2:ℚ)/(1:ℚ)+(1:ℚ)*(1:ℚ)/(1:ℚ)+(1:ℚ)*(1:ℚ)/(1:ℚ))=(1:ℚ) ∧
  ((1/6:ℚ)*(-3/17:ℚ)+(1:ℚ)*(18/17:ℚ)+(1/6:ℚ)*(-3/17:ℚ))=1

private theorem check27 : claim27 := by
  unfold claim27
  decide +kernel

def claim28 : Prop :=
  ((1/6:ℚ)*(3/17:ℚ)+(1/6:ℚ)*(-3/17:ℚ))=0

private theorem check28 : claim28 := by
  unfold claim28
  decide +kernel

def claim29 : Prop :=
  (17/24:ℚ)*(|(-3/17:ℚ)|+|(18/17:ℚ)|+|(-3/17:ℚ)|+|(0:ℚ)|)≤1

private theorem check29 : claim29 := by
  unfold claim29
  decide +kernel

def claim30 : Prop :=
  ((1/6:ℚ)*(-3/17:ℚ)+(1/6:ℚ)*(3/17:ℚ))=0

private theorem check30 : claim30 := by
  unfold claim30
  decide +kernel

def claim31 : Prop :=
  (17/24:ℚ)*(|(0:ℚ)|+|(-3/17:ℚ)|+|(18/17:ℚ)|+|(-3/17:ℚ)|)≤1

private theorem check31 : claim31 := by
  unfold claim31
  decide +kernel

def claim32 : Prop :=
  (1/6:ℚ)*((1:ℚ)*(-1:ℚ)/(1:ℚ))=(-1/6:ℚ) ∧
  ((-1/6:ℚ)*(18/17:ℚ)+(1:ℚ)*(3/17:ℚ))=0

private theorem check32 : claim32 := by
  unfold claim32
  decide +kernel

def claim33 : Prop :=
  ((-1/6:ℚ)*(-3/17:ℚ)+(1/6:ℚ)*(-3/17:ℚ))=0

private theorem check33 : claim33 := by
  unfold claim33
  decide +kernel

def claim34 : Prop :=
  ((-1/6:ℚ)*(3/17:ℚ)+(1/6:ℚ)*(-3/17:ℚ)+(1:ℚ)*(18/17:ℚ))=1

private theorem check34 : claim34 := by
  unfold claim34
  decide +kernel

def claim35 : Prop :=
  (17/24:ℚ)*(|(3/17:ℚ)|+|(0:ℚ)|+|(-3/17:ℚ)|+|(18/17:ℚ)|)≤1

private theorem check35 : claim35 := by
  unfold claim35
  decide +kernel

def claim36 : Prop :=
  1+((1/3:ℚ)+(1/3:ℚ)+(1/3:ℚ)+(1/3:ℚ)+(1:ℚ))≤(5:ℚ) ∧ 5≤(5:ℚ)

private theorem check36 : claim36 := by
  unfold claim36
  decide +kernel

def claim37 : Prop :=
  ((-1:ℚ)*(-1:ℚ)*(1:ℚ)+(-1:ℚ)*(-1:ℚ)*(1:ℚ)+(2:ℚ)*(2:ℚ)*(1:ℚ))=(6:ℚ)

private theorem check37 : claim37 := by
  unfold claim37
  decide +kernel

def claim38 : Prop :=
  ((-1:ℚ)*(-1:ℚ)*(1:ℚ))=(1:ℚ)

private theorem check38 : claim38 := by
  unfold claim38
  decide +kernel

def claim39 : Prop :=
  ((0:ℚ))=(0:ℚ)

private theorem check39 : claim39 := by
  unfold claim39
  decide +kernel

def claim40 : Prop :=
  ((-1:ℚ)*(1:ℚ)*(1:ℚ))=(-1:ℚ)

private theorem check40 : claim40 := by
  unfold claim40
  decide +kernel

def claim41 : Prop :=
  ((1:ℚ)*(-1:ℚ)*(1:ℚ))=(-1:ℚ)

private theorem check41 : claim41 := by
  unfold claim41
  decide +kernel

def claim42 : Prop :=
  ((-1:ℚ)*(-1:ℚ)*(1:ℚ)+(1:ℚ)*(1:ℚ)*(1:ℚ)+(2:ℚ)*(2:ℚ)*(1:ℚ))=(6:ℚ)

private theorem check42 : claim42 := by
  unfold claim42
  decide +kernel

def claim43 : Prop :=
  ((-1:ℚ)*(1:ℚ)+(-1:ℚ)*(-1:ℚ))=(0:ℚ)

private theorem check43 : claim43 := by
  unfold claim43
  decide +kernel

def claim44 : Prop :=
  ((-1:ℚ)*(1:ℚ)+(-1:ℚ)*(2:ℚ))=(-3:ℚ)

private theorem check44 : claim44 := by
  unfold claim44
  decide +kernel

def claim45 : Prop :=
  ((-1:ℚ)*(2:ℚ))=(-2:ℚ)

private theorem check45 : claim45 := by
  unfold claim45
  decide +kernel

def claim46 : Prop :=
  ((1:ℚ)*(-1:ℚ))=(-1:ℚ)

private theorem check46 : claim46 := by
  unfold claim46
  decide +kernel

def claim47 : Prop :=
  ((2:ℚ)*(1:ℚ))=(2:ℚ)

private theorem check47 : claim47 := by
  unfold claim47
  decide +kernel

def claim48 : Prop :=
  ((2:ℚ)*(2:ℚ))=(4:ℚ)

private theorem check48 : claim48 := by
  unfold claim48
  decide +kernel

def claim49 : Prop :=
  ((2:ℚ)*(-1:ℚ))=(-2:ℚ)

private theorem check49 : claim49 := by
  unfold claim49
  decide +kernel

def claim50 : Prop :=
  ((1:ℚ)*(0:ℚ)^2+(1:ℚ)*(-3:ℚ)^2+(1:ℚ)*(-2:ℚ)^2+(1:ℚ)*(-1:ℚ)^2+(1:ℚ)*(2:ℚ)^2+(1:ℚ)*(4:ℚ)^2+(1:ℚ)*(0:ℚ)^2+(1:ℚ)*(-2:ℚ)^2)=(38:ℚ)

private theorem check50 : claim50 := by
  unfold claim50
  decide +kernel

def claim51 : Prop :=
  ((1:ℚ)*(0:ℚ)^4+(1:ℚ)*(-3:ℚ)^4+(1:ℚ)*(-2:ℚ)^4+(1:ℚ)*(-1:ℚ)^4+(1:ℚ)*(2:ℚ)^4+(1:ℚ)*(4:ℚ)^4+(1:ℚ)*(0:ℚ)^4+(1:ℚ)*(-2:ℚ)^4)=(386:ℚ)

private theorem check51 : claim51 := by
  unfold claim51
  decide +kernel

def claim52 : Prop :=
  (1/6:ℚ)*((1:ℚ)*(0:ℚ)^2+(-1:ℚ)*(-2:ℚ)^2)^2=(8/3:ℚ)

private theorem check52 : claim52 := by
  unfold claim52
  decide +kernel

def claim53 : Prop :=
  (1/6:ℚ)*((1:ℚ)*(4:ℚ)^2+(-1:ℚ)*(0:ℚ)^2)^2=(128/3:ℚ)

private theorem check53 : claim53 := by
  unfold claim53
  decide +kernel

def claim54 : Prop :=
  (1/6:ℚ)*((1:ℚ)*(2:ℚ)^2+(-1:ℚ)*(4:ℚ)^2)^2=(24:ℚ)

private theorem check54 : claim54 := by
  unfold claim54
  decide +kernel

def claim55 : Prop :=
  (1/6:ℚ)*((1:ℚ)*(2:ℚ)^2+(-1:ℚ)*(-2:ℚ)^2)^2=(0:ℚ)

private theorem check55 : claim55 := by
  unfold claim55
  decide +kernel

def claim56 : Prop :=
  (1/5:ℚ)*((1:ℚ)*(0:ℚ)^2+(1:ℚ)*(-3:ℚ)^2+(1:ℚ)*(-2:ℚ)^2+(-1:ℚ)*(-1:ℚ)^2+(-1:ℚ)*(4:ℚ)^2)^2=(16/5:ℚ)

private theorem check56 : claim56 := by
  unfold claim56
  decide +kernel

def claim57 : Prop :=
  (38:ℚ)^2=8*(361/16:ℚ)*((1:ℚ)+(1:ℚ)+(1:ℚ)+(1:ℚ)+(1:ℚ)+(1:ℚ)+(1:ℚ)+(1:ℚ)) ∧
  (386:ℚ)+((8/3:ℚ)+(128/3:ℚ)+(24:ℚ)+(0:ℚ)+(16/5:ℚ))=8*(3439/60:ℚ) ∧
  0<(361/16:ℚ) ∧ (361/16:ℚ)≤(3439/60:ℚ)

private theorem check57 : claim57 := by
  unfold claim57
  decide +kernel

theorem constraints : (((((claim0 ∧ (claim1 ∧ claim2)) ∧ ((claim3 ∧ claim4) ∧ (claim5 ∧ claim6))) ∧ ((claim7 ∧ (claim8 ∧ claim9)) ∧ ((claim10 ∧ claim11) ∧ (claim12 ∧ claim13)))) ∧ (((claim14 ∧ (claim15 ∧ claim16)) ∧ ((claim17 ∧ claim18) ∧ (claim19 ∧ claim20))) ∧ (((claim21 ∧ claim22) ∧ (claim23 ∧ claim24)) ∧ ((claim25 ∧ claim26) ∧ (claim27 ∧ claim28))))) ∧ ((((claim29 ∧ (claim30 ∧ claim31)) ∧ ((claim32 ∧ claim33) ∧ (claim34 ∧ claim35))) ∧ ((claim36 ∧ (claim37 ∧ claim38)) ∧ ((claim39 ∧ claim40) ∧ (claim41 ∧ claim42)))) ∧ (((claim43 ∧ (claim44 ∧ claim45)) ∧ ((claim46 ∧ claim47) ∧ (claim48 ∧ claim49))) ∧ (((claim50 ∧ claim51) ∧ (claim52 ∧ claim53)) ∧ ((claim54 ∧ claim55) ∧ (claim56 ∧ claim57)))))) :=
  ⟨⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨⟨check3, check4⟩, ⟨check5, check6⟩⟩⟩, ⟨⟨check7, ⟨check8, check9⟩⟩, ⟨⟨check10, check11⟩, ⟨check12, check13⟩⟩⟩⟩, ⟨⟨⟨check14, ⟨check15, check16⟩⟩, ⟨⟨check17, check18⟩, ⟨check19, check20⟩⟩⟩, ⟨⟨⟨check21, check22⟩, ⟨check23, check24⟩⟩, ⟨⟨check25, check26⟩, ⟨check27, check28⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check29, ⟨check30, check31⟩⟩, ⟨⟨check32, check33⟩, ⟨check34, check35⟩⟩⟩, ⟨⟨check36, ⟨check37, check38⟩⟩, ⟨⟨check39, check40⟩, ⟨check41, check42⟩⟩⟩⟩, ⟨⟨⟨check43, ⟨check44, check45⟩⟩, ⟨⟨check46, check47⟩, ⟨check48, check49⟩⟩⟩, ⟨⟨⟨check50, check51⟩, ⟨check52, check53⟩⟩, ⟨⟨check54, check55⟩, ⟨check56, check57⟩⟩⟩⟩⟩⟩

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
