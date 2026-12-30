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
  2+17=19

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  ((0:ℚ))=0 ∧
  ((1:ℚ)*(1:ℚ)+(-1:ℚ)*(1:ℚ))=0

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  ((-1:ℚ)*(1:ℚ)+(1:ℚ)*(1:ℚ))=0

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  ((-2:ℚ)*(1:ℚ)+(2:ℚ)*(1:ℚ))=0

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  ((2:ℚ)*(1:ℚ)+(-2:ℚ)*(1:ℚ))=0

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  0<(1/1280000000:ℚ) ∧
  0<(1/1280000000:ℚ) ∧
  0<(31999/1280000000:ℚ) ∧
  0<(31999/1280000000:ℚ)

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  (0:ℚ)-(0:ℚ)=(0:ℚ) ∧ |(0:ℚ)|-|(0:ℚ)|=(0:ℚ) ∧
  (1:ℚ)-(0:ℚ)=(1:ℚ) ∧ |(1:ℚ)|-|(0:ℚ)|=(1:ℚ) ∧
  (0:ℚ)-(0:ℚ)=(0:ℚ) ∧ |(0:ℚ)|-|(0:ℚ)|=(0:ℚ) ∧
  (0:ℚ)-(1:ℚ)=(-1:ℚ) ∧ |(0:ℚ)|-|(1:ℚ)|=(-1:ℚ)

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  0<(31999/40960000000000:ℚ) ∧ (31999/40960000000000:ℚ)*((1:ℚ)*(1:ℚ)/(1/1280000000:ℚ)+(-1:ℚ)*(-1:ℚ)/(31999/1280000000:ℚ))=1 ∧
  (31999/40960000000000:ℚ)*((1:ℚ)*(1:ℚ)/(1/1280000000:ℚ)+(-1:ℚ)*(-1:ℚ)/(31999/1280000000:ℚ))=(1:ℚ) ∧ (1:ℚ)≤1

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

def claim9 : Prop :=
  0<(1:ℚ) ∧ (1:ℚ)≤1 ∧ 1≤(2:ℚ)

private theorem check9 : claim9 := by
  unfold claim9
  decide +kernel

def claim10 : Prop :=
  (31999/40960000000000:ℚ)*((1:ℚ)*(1:ℚ)/(1/1280000000:ℚ)+(-1:ℚ)*(-1:ℚ)/(31999/1280000000:ℚ))=(1:ℚ) ∧
  ((1:ℚ)*(1:ℚ))=1

private theorem check10 : claim10 := by
  unfold claim10
  decide +kernel

def claim11 : Prop :=
  (1:ℚ)=1

private theorem check11 : claim11 := by
  unfold claim11
  decide +kernel

def claim12 : Prop :=
  (31999/40960000000000:ℚ)*((0:ℚ))=(0:ℚ)

private theorem check12 : claim12 := by
  unfold claim12
  decide +kernel

def claim13 : Prop :=
  (0:ℚ)=0

private theorem check13 : claim13 := by
  unfold claim13
  decide +kernel

def claim14 : Prop :=
  (1:ℚ)*(|(1:ℚ)|+|(0:ℚ)|)≤1

private theorem check14 : claim14 := by
  unfold claim14
  decide +kernel

def claim15 : Prop :=
  (1:ℚ)*(|(0:ℚ)|+|(1:ℚ)|)≤1

private theorem check15 : claim15 := by
  unfold claim15
  decide +kernel

def claim16 : Prop :=
  1+(1:ℚ)≤(2:ℚ) ∧
  1+(1:ℚ)≤(2:ℚ)

private theorem check16 : claim16 := by
  unfold claim16
  decide +kernel

def claim17 : Prop :=
  (1:ℚ)≤(1:ℚ) ∧ (1:ℚ)≤(2:ℚ) ∧
  (1:ℚ)≤(2:ℚ) ∧ (2:ℚ)≤(2:ℚ)

private theorem check17 : claim17 := by
  unfold claim17
  decide +kernel

def claim18 : Prop :=
  ((1:ℚ)*(1:ℚ)*(1/1280000000:ℚ)+(1:ℚ)*(1:ℚ)*(31999/1280000000:ℚ))=(1/40000:ℚ)

private theorem check18 : claim18 := by
  unfold claim18
  decide +kernel

def claim19 : Prop :=
  ((0:ℚ))=(0:ℚ)

private theorem check19 : claim19 := by
  unfold claim19
  decide +kernel

def claim20 : Prop :=
  ((1:ℚ)*(1:ℚ))=(1:ℚ)

private theorem check20 : claim20 := by
  unfold claim20
  decide +kernel

def claim21 : Prop :=
  ((1/1280000000:ℚ)*(1:ℚ)^2+(1/1280000000:ℚ)*(1:ℚ)^2+(31999/1280000000:ℚ)*(1:ℚ)^2+(31999/1280000000:ℚ)*(1:ℚ)^2)=(1/20000:ℚ)

private theorem check21 : claim21 := by
  unfold claim21
  decide +kernel

def claim22 : Prop :=
  ((1/1280000000:ℚ)*(1:ℚ)^4+(1/1280000000:ℚ)*(1:ℚ)^4+(31999/1280000000:ℚ)*(1:ℚ)^4+(31999/1280000000:ℚ)*(1:ℚ)^4)=(1/20000:ℚ)

private theorem check22 : claim22 := by
  unfold claim22
  decide +kernel

def claim23 : Prop :=
  (31999/40960000000000:ℚ)*((1:ℚ)*(1:ℚ)^2+(-1:ℚ)*(1:ℚ)^2)^2=(0:ℚ)

private theorem check23 : claim23 := by
  unfold claim23
  decide +kernel

def claim24 : Prop :=
  (1/20000:ℚ)^2=8*(1/160000:ℚ)*((1/1280000000:ℚ)+(1/1280000000:ℚ)+(31999/1280000000:ℚ)+(31999/1280000000:ℚ)) ∧
  (1/20000:ℚ)+((0:ℚ)+(0:ℚ))=8*(1/160000:ℚ) ∧
  0<(1/160000:ℚ) ∧ (1/160000:ℚ)≤(1/160000:ℚ)

private theorem check24 : claim24 := by
  unfold claim24
  decide +kernel

def claim25 : Prop :=
  ((2:ℚ)*(1:ℚ)+(-1:ℚ)*(2:ℚ))=0

private theorem check25 : claim25 := by
  unfold claim25
  decide +kernel

def claim26 : Prop :=
  ((-2:ℚ)*(1:ℚ)+(1:ℚ)*(2:ℚ))=0

private theorem check26 : claim26 := by
  unfold claim26
  decide +kernel

def claim27 : Prop :=
  ((0:ℚ))=(0:ℚ)+(0:ℚ)

private theorem check27 : claim27 := by
  unfold claim27
  decide +kernel

def claim28 : Prop :=
  ((-2:ℚ)*(1/4:ℚ))=(-1:ℚ)+(1/2:ℚ)

private theorem check28 : claim28 := by
  unfold claim28
  decide +kernel

def claim29 : Prop :=
  0<(1/2:ℚ) ∧ (1/2:ℚ)<1

private theorem check29 : claim29 := by
  unfold claim29
  decide +kernel

def claim30 : Prop :=
  0<(31999/5120000000:ℚ)

private theorem check30 : claim30 := by
  unfold claim30
  decide +kernel

def claim31 : Prop :=
  (1:ℚ)-(-1:ℚ)=(2:ℚ) ∧ |(1:ℚ)|-|(-1:ℚ)|=(0:ℚ) ∧
  (-1:ℚ)-(0:ℚ)=(-1:ℚ) ∧ |(-1:ℚ)|-|(0:ℚ)|=(1:ℚ)

private theorem check31 : claim31 := by
  unfold claim31
  decide +kernel

def claim32 : Prop :=
  0<(31999/163840000000000:ℚ) ∧ (31999/163840000000000:ℚ)*((2:ℚ)*(2:ℚ)/(1/1280000000:ℚ)+(-1:ℚ)*(-1:ℚ)/(31999/5120000000:ℚ))=1 ∧
  (31999/163840000000000:ℚ)*((1:ℚ)*(1:ℚ)/(31999/5120000000:ℚ))=(1/32000:ℚ) ∧ (1/32000:ℚ)≤1

private theorem check32 : claim32 := by
  unfold claim32
  decide +kernel

def claim33 : Prop :=
  (31999/163840000000000:ℚ)*((0:ℚ))=(0:ℚ)

private theorem check33 : claim33 := by
  unfold claim33
  decide +kernel

def claim34 : Prop :=
  (31999/163840000000000:ℚ)*((2:ℚ)*(2:ℚ)/(1/1280000000:ℚ)+(-1:ℚ)*(-1:ℚ)/(31999/5120000000:ℚ))=(1:ℚ)

private theorem check34 : claim34 := by
  unfold claim34
  decide +kernel

def claim35 : Prop :=
  1+(1/32000:ℚ)≤(2:ℚ)

private theorem check35 : claim35 := by
  unfold claim35
  decide +kernel

def claim36 : Prop :=
  (1:ℚ)≤(32001/32000:ℚ) ∧ (32001/32000:ℚ)≤(2:ℚ)

private theorem check36 : claim36 := by
  unfold claim36
  decide +kernel

def claim37 : Prop :=
  ((1:ℚ)*(1:ℚ)*(1/1280000000:ℚ)+(2:ℚ)*(2:ℚ)*(31999/5120000000:ℚ))=(1/40000:ℚ)

private theorem check37 : claim37 := by
  unfold claim37
  decide +kernel

def claim38 : Prop :=
  ((2:ℚ)*(1:ℚ))=(2:ℚ)

private theorem check38 : claim38 := by
  unfold claim38
  decide +kernel

def claim39 : Prop :=
  ((1/1280000000:ℚ)*(1:ℚ)^2+(1/1280000000:ℚ)*(1:ℚ)^2+(31999/1280000000:ℚ)*(1:ℚ)^2+(31999/5120000000:ℚ)*(2:ℚ)^2)=(1/20000:ℚ)

private theorem check39 : claim39 := by
  unfold claim39
  decide +kernel

def claim40 : Prop :=
  ((1/1280000000:ℚ)*(1:ℚ)^4+(1/1280000000:ℚ)*(1:ℚ)^4+(31999/1280000000:ℚ)*(1:ℚ)^4+(31999/5120000000:ℚ)*(2:ℚ)^4)=(159997/1280000000:ℚ)

private theorem check40 : claim40 := by
  unfold claim40
  decide +kernel

def claim41 : Prop :=
  (31999/163840000000000:ℚ)*((1:ℚ)*(2:ℚ)^2)^2=(31999/10240000000000:ℚ)

private theorem check41 : claim41 := by
  unfold claim41
  decide +kernel

def claim42 : Prop :=
  (1/20000:ℚ)^2=8*(8/800015:ℚ)*((1/1280000000:ℚ)+(1/1280000000:ℚ)+(31999/1280000000:ℚ)+(31999/5120000000:ℚ)) ∧
  (159997/1280000000:ℚ)+((0:ℚ)+(31999/10240000000000:ℚ))=8*(1280007999/81920000000000:ℚ) ∧
  0<(8/800015:ℚ) ∧ (8/800015:ℚ)≤(1280007999/81920000000000:ℚ)

private theorem check42 : claim42 := by
  unfold claim42
  decide +kernel

def claim43 : Prop :=
  2+12=14

private theorem check43 : claim43 := by
  unfold claim43
  decide +kernel

def claim44 : Prop :=
  ((1/1280000000:ℚ)*(1:ℚ)^2+(1/1280000000:ℚ)*(1:ℚ)^2+(31999/5120000000:ℚ)*(2:ℚ)^2+(31999/1280000000:ℚ)*(1:ℚ)^2)=(1/20000:ℚ)

private theorem check44 : claim44 := by
  unfold claim44
  decide +kernel

def claim45 : Prop :=
  ((1/1280000000:ℚ)*(1:ℚ)^4+(1/1280000000:ℚ)*(1:ℚ)^4+(31999/5120000000:ℚ)*(2:ℚ)^4+(31999/1280000000:ℚ)*(1:ℚ)^4)=(159997/1280000000:ℚ)

private theorem check45 : claim45 := by
  unfold claim45
  decide +kernel

def claim46 : Prop :=
  (1/20000:ℚ)^2=8*(8/800015:ℚ)*((1/1280000000:ℚ)+(1/1280000000:ℚ)+(31999/5120000000:ℚ)+(31999/1280000000:ℚ))

private theorem check46 : claim46 := by
  unfold claim46
  decide +kernel

def claim47 : Prop :=
  0<(1:ℚ) ∧ (1:ℚ)≤1 ∧ 1≤(32001/32000:ℚ)

private theorem check47 : claim47 := by
  unfold claim47
  decide +kernel

def claim48 : Prop :=
  1+(1/32000:ℚ)≤(32001/32000:ℚ) ∧
  1+(1/32000:ℚ)≤(32001/32000:ℚ)

private theorem check48 : claim48 := by
  unfold claim48
  decide +kernel

def claim49 : Prop :=
  (1:ℚ)≤(1:ℚ) ∧ (1:ℚ)≤(32001/32000:ℚ) ∧
  (1:ℚ)≤(32001/32000:ℚ) ∧ (32001/32000:ℚ)≤(32001/32000:ℚ)

private theorem check49 : claim49 := by
  unfold claim49
  decide +kernel

def claim50 : Prop :=
  ((1/1280000000:ℚ)*(1:ℚ)^2+(1/1280000000:ℚ)*(1:ℚ)^2+(31999/5120000000:ℚ)*(2:ℚ)^2+(31999/5120000000:ℚ)*(2:ℚ)^2)=(1/20000:ℚ)

private theorem check50 : claim50 := by
  unfold claim50
  decide +kernel

def claim51 : Prop :=
  ((1/1280000000:ℚ)*(1:ℚ)^4+(1/1280000000:ℚ)*(1:ℚ)^4+(31999/5120000000:ℚ)*(2:ℚ)^4+(31999/5120000000:ℚ)*(2:ℚ)^4)=(127997/640000000:ℚ)

private theorem check51 : claim51 := by
  unfold claim51
  decide +kernel

def claim52 : Prop :=
  (1/20000:ℚ)^2=8*(4/160015:ℚ)*((1/1280000000:ℚ)+(1/1280000000:ℚ)+(31999/5120000000:ℚ)+(31999/5120000000:ℚ)) ∧
  (127997/640000000:ℚ)+((31999/10240000000000:ℚ)+(31999/10240000000000:ℚ))=8*(1024007999/40960000000000:ℚ) ∧
  0<(4/160015:ℚ) ∧ (4/160015:ℚ)≤(1024007999/40960000000000:ℚ)

private theorem check52 : claim52 := by
  unfold claim52
  decide +kernel

def claim53 : Prop :=
  2+16=18

private theorem check53 : claim53 := by
  unfold claim53
  decide +kernel

def claim54 : Prop :=
  ((2:ℚ)*(1:ℚ)+(1:ℚ)*(-2:ℚ))=0

private theorem check54 : claim54 := by
  unfold claim54
  decide +kernel

def claim55 : Prop :=
  ((1:ℚ)*(1:ℚ)+(1:ℚ)*(1:ℚ)+(1:ℚ)*(-2:ℚ))=0 ∧
  ((-3:ℚ)*(1:ℚ)+(1:ℚ)*(1:ℚ)+(1:ℚ)*(2:ℚ))=0

private theorem check55 : claim55 := by
  unfold claim55
  decide +kernel

def claim56 : Prop :=
  ((3:ℚ)*(1:ℚ)+(-1:ℚ)*(1:ℚ)+(1:ℚ)*(-2:ℚ))=0 ∧
  ((-1:ℚ)*(1:ℚ)+(-1:ℚ)*(1:ℚ)+(1:ℚ)*(2:ℚ))=0

private theorem check56 : claim56 := by
  unfold claim56
  decide +kernel

def claim57 : Prop :=
  ((-1:ℚ)*(1/2:ℚ))=(-1:ℚ)+(1/2:ℚ)

private theorem check57 : claim57 := by
  unfold claim57
  decide +kernel

def claim58 : Prop :=
  ((1:ℚ)*(7/8:ℚ)+(1:ℚ)*(1/8:ℚ))=(1:ℚ)+(0:ℚ)

private theorem check58 : claim58 := by
  unfold claim58
  decide +kernel

def claim59 : Prop :=
  ((2:ℚ)*(7/8:ℚ)+(-2:ℚ)*(1/8:ℚ))=(1:ℚ)+(1/2:ℚ)

private theorem check59 : claim59 := by
  unfold claim59
  decide +kernel

def claim60 : Prop :=
  0<(31999/2560000000:ℚ) ∧
  0<(31999/10240000000:ℚ)

private theorem check60 : claim60 := by
  unfold claim60
  decide +kernel

def claim61 : Prop :=
  0<(31999/81920000000000:ℚ) ∧ (31999/81920000000000:ℚ)*((1:ℚ)*(1:ℚ)/(1/1280000000:ℚ)+(1:ℚ)*(1:ℚ)/(1/1280000000:ℚ)+(-1:ℚ)*(-1:ℚ)/(31999/2560000000:ℚ))=1 ∧
  (31999/81920000000000:ℚ)*((1:ℚ)*(1:ℚ)/(1/1280000000:ℚ)+(1:ℚ)*(1:ℚ)/(1/1280000000:ℚ)+(-1:ℚ)*(-1:ℚ)/(31999/2560000000:ℚ))=(1:ℚ) ∧ (1:ℚ)≤1

private theorem check61 : claim61 := by
  unfold claim61
  decide +kernel

def claim62 : Prop :=
  (-1:ℚ)-(1:ℚ)=(-2:ℚ) ∧ |(-1:ℚ)|-|(1:ℚ)|=(0:ℚ)

private theorem check62 : claim62 := by
  unfold claim62
  decide +kernel

def claim63 : Prop :=
  0<(31999/327680000000000:ℚ) ∧ (31999/327680000000000:ℚ)*((2:ℚ)*(2:ℚ)/(1/1280000000:ℚ)+(-2:ℚ)*(-2:ℚ)/(1/1280000000:ℚ)+(1:ℚ)*(1:ℚ)/(31999/10240000000:ℚ))=1 ∧
  (31999/327680000000000:ℚ)*((1:ℚ)*(1:ℚ)/(31999/10240000000:ℚ))=(1/32000:ℚ) ∧ (1/32000:ℚ)≤1

private theorem check63 : claim63 := by
  unfold claim63
  decide +kernel

def claim64 : Prop :=
  (31999/81920000000000:ℚ)*((1:ℚ)*(1:ℚ)/(1/1280000000:ℚ)+(1:ℚ)*(1:ℚ)/(1/1280000000:ℚ)+(-1:ℚ)*(-1:ℚ)/(31999/2560000000:ℚ))=(1:ℚ)

private theorem check64 : claim64 := by
  unfold claim64
  decide +kernel

def claim65 : Prop :=
  (31999/81920000000000:ℚ)*((1:ℚ)*(2:ℚ)/(1/1280000000:ℚ)+(1:ℚ)*(-2:ℚ)/(1/1280000000:ℚ))=(0:ℚ)

private theorem check65 : claim65 := by
  unfold claim65
  decide +kernel

def claim66 : Prop :=
  (31999/327680000000000:ℚ)*((2:ℚ)*(1:ℚ)/(1/1280000000:ℚ)+(-2:ℚ)*(1:ℚ)/(1/1280000000:ℚ))=(0:ℚ)

private theorem check66 : claim66 := by
  unfold claim66
  decide +kernel

def claim67 : Prop :=
  (31999/327680000000000:ℚ)*((2:ℚ)*(2:ℚ)/(1/1280000000:ℚ)+(-2:ℚ)*(-2:ℚ)/(1/1280000000:ℚ)+(1:ℚ)*(1:ℚ)/(31999/10240000000:ℚ))=(1:ℚ)

private theorem check67 : claim67 := by
  unfold claim67
  decide +kernel

def claim68 : Prop :=
  ((1:ℚ)*(1:ℚ)*(1/1280000000:ℚ)+(1:ℚ)*(1:ℚ)*(31999/2560000000:ℚ)+(-2:ℚ)*(-2:ℚ)*(31999/10240000000:ℚ))=(1/40000:ℚ)

private theorem check68 : claim68 := by
  unfold claim68
  decide +kernel

def claim69 : Prop :=
  ((1:ℚ)*(1:ℚ)*(31999/2560000000:ℚ)+(-2:ℚ)*(2:ℚ)*(31999/10240000000:ℚ))=(0:ℚ)

private theorem check69 : claim69 := by
  unfold claim69
  decide +kernel

def claim70 : Prop :=
  ((1:ℚ)*(1:ℚ)*(31999/2560000000:ℚ)+(2:ℚ)*(-2:ℚ)*(31999/10240000000:ℚ))=(0:ℚ)

private theorem check70 : claim70 := by
  unfold claim70
  decide +kernel

def claim71 : Prop :=
  ((1:ℚ)*(1:ℚ)*(1/1280000000:ℚ)+(1:ℚ)*(1:ℚ)*(31999/2560000000:ℚ)+(2:ℚ)*(2:ℚ)*(31999/10240000000:ℚ))=(1/40000:ℚ)

private theorem check71 : claim71 := by
  unfold claim71
  decide +kernel

def claim72 : Prop :=
  ((1:ℚ)*(1:ℚ)+(1:ℚ)*(1:ℚ))=(2:ℚ)

private theorem check72 : claim72 := by
  unfold claim72
  decide +kernel

def claim73 : Prop :=
  ((-2:ℚ)*(1:ℚ)+(2:ℚ)*(1:ℚ))=(0:ℚ)

private theorem check73 : claim73 := by
  unfold claim73
  decide +kernel

def claim74 : Prop :=
  ((1/1280000000:ℚ)*(1:ℚ)^2+(1/1280000000:ℚ)*(1:ℚ)^2+(31999/2560000000:ℚ)*(2:ℚ)^2+(31999/10240000000:ℚ)*(0:ℚ)^2)=(1/20000:ℚ)

private theorem check74 : claim74 := by
  unfold claim74
  decide +kernel

def claim75 : Prop :=
  ((1/1280000000:ℚ)*(1:ℚ)^4+(1/1280000000:ℚ)*(1:ℚ)^4+(31999/2560000000:ℚ)*(2:ℚ)^4+(31999/10240000000:ℚ)*(0:ℚ)^4)=(127997/640000000:ℚ)

private theorem check75 : claim75 := by
  unfold claim75
  decide +kernel

def claim76 : Prop :=
  (31999/81920000000000:ℚ)*((1:ℚ)*(1:ℚ)^2+(1:ℚ)*(1:ℚ)^2+(-1:ℚ)*(2:ℚ)^2)^2=(31999/20480000000000:ℚ)

private theorem check76 : claim76 := by
  unfold claim76
  decide +kernel

def claim77 : Prop :=
  (31999/327680000000000:ℚ)*((1:ℚ)*(0:ℚ)^2)^2=(0:ℚ)

private theorem check77 : claim77 := by
  unfold claim77
  decide +kernel

def claim78 : Prop :=
  (1/20000:ℚ)^2=8*(16/800055:ℚ)*((1/1280000000:ℚ)+(1/1280000000:ℚ)+(31999/2560000000:ℚ)+(31999/10240000000:ℚ)) ∧
  (127997/640000000:ℚ)+((31999/20480000000000:ℚ)+(0:ℚ))=8*(4095935999/163840000000000:ℚ) ∧
  0<(16/800055:ℚ) ∧ (16/800055:ℚ)≤(4095935999/163840000000000:ℚ)

private theorem check78 : claim78 := by
  unfold claim78
  decide +kernel

def claim79 : Prop :=
  2+15=17

private theorem check79 : claim79 := by
  unfold claim79
  decide +kernel

def claim80 : Prop :=
  ((-1:ℚ)*(2:ℚ)+(-1:ℚ)*(-2:ℚ))=0 ∧
  ((4:ℚ)*(1:ℚ)+(-1:ℚ)*(2:ℚ)+(-1:ℚ)*(2:ℚ))=0

private theorem check80 : claim80 := by
  unfold claim80
  decide +kernel

def claim81 : Prop :=
  ((4:ℚ)*(1:ℚ)+(-1:ℚ)*(2:ℚ)+(1:ℚ)*(-2:ℚ))=0 ∧
  ((-1:ℚ)*(2:ℚ)+(1:ℚ)*(2:ℚ))=0

private theorem check81 : claim81 := by
  unfold claim81
  decide +kernel

def claim82 : Prop :=
  0<(31999/327680000000000:ℚ) ∧ (31999/327680000000000:ℚ)*((2:ℚ)*(2:ℚ)/(1/1280000000:ℚ)+(2:ℚ)*(2:ℚ)/(1/1280000000:ℚ)+(-1:ℚ)*(-1:ℚ)/(31999/10240000000:ℚ))=1

private theorem check82 : claim82 := by
  unfold claim82
  decide +kernel

def claim83 : Prop :=
  (31999/327680000000000:ℚ)*((2:ℚ)*(2:ℚ)/(1/1280000000:ℚ)+(-2:ℚ)*(2:ℚ)/(1/1280000000:ℚ))=(0:ℚ)

private theorem check83 : claim83 := by
  unfold claim83
  decide +kernel

def claim84 : Prop :=
  (31999/327680000000000:ℚ)*((2:ℚ)*(2:ℚ)/(1/1280000000:ℚ)+(2:ℚ)*(-2:ℚ)/(1/1280000000:ℚ))=(0:ℚ)

private theorem check84 : claim84 := by
  unfold claim84
  decide +kernel

def claim85 : Prop :=
  (31999/327680000000000:ℚ)*((2:ℚ)*(2:ℚ)/(1/1280000000:ℚ)+(2:ℚ)*(2:ℚ)/(1/1280000000:ℚ)+(-1:ℚ)*(-1:ℚ)/(31999/10240000000:ℚ))=(1:ℚ)

private theorem check85 : claim85 := by
  unfold claim85
  decide +kernel

def claim86 : Prop :=
  ((1:ℚ)*(1:ℚ)*(1/1280000000:ℚ)+(2:ℚ)*(2:ℚ)*(31999/10240000000:ℚ)+(-2:ℚ)*(-2:ℚ)*(31999/10240000000:ℚ))=(1/40000:ℚ)

private theorem check86 : claim86 := by
  unfold claim86
  decide +kernel

def claim87 : Prop :=
  ((2:ℚ)*(2:ℚ)*(31999/10240000000:ℚ)+(-2:ℚ)*(2:ℚ)*(31999/10240000000:ℚ))=(0:ℚ)

private theorem check87 : claim87 := by
  unfold claim87
  decide +kernel

def claim88 : Prop :=
  ((2:ℚ)*(2:ℚ)*(31999/10240000000:ℚ)+(2:ℚ)*(-2:ℚ)*(31999/10240000000:ℚ))=(0:ℚ)

private theorem check88 : claim88 := by
  unfold claim88
  decide +kernel

def claim89 : Prop :=
  ((1:ℚ)*(1:ℚ)*(1/1280000000:ℚ)+(2:ℚ)*(2:ℚ)*(31999/10240000000:ℚ)+(2:ℚ)*(2:ℚ)*(31999/10240000000:ℚ))=(1/40000:ℚ)

private theorem check89 : claim89 := by
  unfold claim89
  decide +kernel

def claim90 : Prop :=
  ((2:ℚ)*(1:ℚ)+(2:ℚ)*(1:ℚ))=(4:ℚ)

private theorem check90 : claim90 := by
  unfold claim90
  decide +kernel

def claim91 : Prop :=
  ((1/1280000000:ℚ)*(1:ℚ)^2+(1/1280000000:ℚ)*(1:ℚ)^2+(31999/10240000000:ℚ)*(4:ℚ)^2+(31999/10240000000:ℚ)*(0:ℚ)^2)=(1/20000:ℚ)

private theorem check91 : claim91 := by
  unfold claim91
  decide +kernel

def claim92 : Prop :=
  ((1/1280000000:ℚ)*(1:ℚ)^4+(1/1280000000:ℚ)*(1:ℚ)^4+(31999/10240000000:ℚ)*(4:ℚ)^4+(31999/10240000000:ℚ)*(0:ℚ)^4)=(102397/128000000:ℚ)

private theorem check92 : claim92 := by
  unfold claim92
  decide +kernel

def claim93 : Prop :=
  (31999/327680000000000:ℚ)*((1:ℚ)*(4:ℚ)^2)^2=(31999/1280000000000:ℚ)

private theorem check93 : claim93 := by
  unfold claim93
  decide +kernel

def claim94 : Prop :=
  (1/20000:ℚ)^2=8*(8/160035:ℚ)*((1/1280000000:ℚ)+(1/1280000000:ℚ)+(31999/10240000000:ℚ)+(31999/10240000000:ℚ)) ∧
  (102397/128000000:ℚ)+((0:ℚ)+(31999/1280000000000:ℚ))=8*(1024001999/10240000000000:ℚ) ∧
  0<(8/160035:ℚ) ∧ (8/160035:ℚ)≤(1024001999/10240000000000:ℚ)

private theorem check94 : claim94 := by
  unfold claim94
  decide +kernel

def claim95 : Prop :=
  ((-3:ℚ)*(1:ℚ)+(1:ℚ)*(2:ℚ)+(1:ℚ)*(1:ℚ))=0

private theorem check95 : claim95 := by
  unfold claim95
  decide +kernel

def claim96 : Prop :=
  ((1:ℚ)*(1:ℚ)+(-1:ℚ)*(2:ℚ)+(1:ℚ)*(1:ℚ))=0

private theorem check96 : claim96 := by
  unfold claim96
  decide +kernel

def claim97 : Prop :=
  0<(31999/6400000000:ℚ) ∧
  0<(31999/6400000000:ℚ)

private theorem check97 : claim97 := by
  unfold claim97
  decide +kernel

def claim98 : Prop :=
  0<(31999/204800000000000:ℚ) ∧ (31999/204800000000000:ℚ)*((1:ℚ)*(1:ℚ)/(1/1280000000:ℚ)+(2:ℚ)*(2:ℚ)/(1/1280000000:ℚ)+(-1:ℚ)*(-1:ℚ)/(31999/6400000000:ℚ))=1 ∧
  (31999/204800000000000:ℚ)*((1:ℚ)*(1:ℚ)/(1/1280000000:ℚ)+(-1:ℚ)*(-1:ℚ)/(31999/6400000000:ℚ))=(8001/40000:ℚ) ∧ (8001/40000:ℚ)≤1

private theorem check98 : claim98 := by
  unfold claim98
  decide +kernel

def claim99 : Prop :=
  (0:ℚ)-(-1:ℚ)=(1:ℚ) ∧ |(0:ℚ)|-|(-1:ℚ)|=(-1:ℚ)

private theorem check99 : claim99 := by
  unfold claim99
  decide +kernel

def claim100 : Prop :=
  0<(31999/204800000000000:ℚ) ∧ (31999/204800000000000:ℚ)*((2:ℚ)*(2:ℚ)/(1/1280000000:ℚ)+(-1:ℚ)*(-1:ℚ)/(1/1280000000:ℚ)+(1:ℚ)*(1:ℚ)/(31999/6400000000:ℚ))=1

private theorem check100 : claim100 := by
  unfold claim100
  decide +kernel

def claim101 : Prop :=
  0<(1:ℚ) ∧ (1:ℚ)≤1 ∧ 1≤(48001/40000:ℚ)

private theorem check101 : claim101 := by
  unfold claim101
  decide +kernel

def claim102 : Prop :=
  (31999/204800000000000:ℚ)*((1:ℚ)*(1:ℚ)/(1/1280000000:ℚ)+(2:ℚ)*(2:ℚ)/(1/1280000000:ℚ)+(-1:ℚ)*(-1:ℚ)/(31999/6400000000:ℚ))=(1:ℚ)

private theorem check102 : claim102 := by
  unfold claim102
  decide +kernel

def claim103 : Prop :=
  (31999/204800000000000:ℚ)*((1:ℚ)*(2:ℚ)/(1/1280000000:ℚ)+(2:ℚ)*(-1:ℚ)/(1/1280000000:ℚ))=(0:ℚ)

private theorem check103 : claim103 := by
  unfold claim103
  decide +kernel

def claim104 : Prop :=
  (31999/204800000000000:ℚ)*((2:ℚ)*(1:ℚ)/(1/1280000000:ℚ)+(-1:ℚ)*(2:ℚ)/(1/1280000000:ℚ))=(0:ℚ)

private theorem check104 : claim104 := by
  unfold claim104
  decide +kernel

def claim105 : Prop :=
  (31999/204800000000000:ℚ)*((2:ℚ)*(2:ℚ)/(1/1280000000:ℚ)+(-1:ℚ)*(-1:ℚ)/(1/1280000000:ℚ)+(1:ℚ)*(1:ℚ)/(31999/6400000000:ℚ))=(1:ℚ)

private theorem check105 : claim105 := by
  unfold claim105
  decide +kernel

def claim106 : Prop :=
  1+(8001/40000:ℚ)≤(48001/40000:ℚ) ∧
  1+(8001/40000:ℚ)≤(48001/40000:ℚ)

private theorem check106 : claim106 := by
  unfold claim106
  decide +kernel

def claim107 : Prop :=
  (1:ℚ)≤(1:ℚ) ∧ (1:ℚ)≤(48001/40000:ℚ) ∧
  (1:ℚ)≤(48001/40000:ℚ) ∧ (48001/40000:ℚ)≤(48001/40000:ℚ)

private theorem check107 : claim107 := by
  unfold claim107
  decide +kernel

def claim108 : Prop :=
  ((1:ℚ)*(1:ℚ)*(1/1280000000:ℚ)+(1:ℚ)*(1:ℚ)*(31999/6400000000:ℚ)+(-2:ℚ)*(-2:ℚ)*(31999/6400000000:ℚ))=(1/40000:ℚ)

private theorem check108 : claim108 := by
  unfold claim108
  decide +kernel

def claim109 : Prop :=
  ((1:ℚ)*(2:ℚ)*(31999/6400000000:ℚ)+(-2:ℚ)*(1:ℚ)*(31999/6400000000:ℚ))=(0:ℚ)

private theorem check109 : claim109 := by
  unfold claim109
  decide +kernel

def claim110 : Prop :=
  ((2:ℚ)*(1:ℚ)*(31999/6400000000:ℚ)+(1:ℚ)*(-2:ℚ)*(31999/6400000000:ℚ))=(0:ℚ)

private theorem check110 : claim110 := by
  unfold claim110
  decide +kernel

def claim111 : Prop :=
  ((1:ℚ)*(1:ℚ)*(1/1280000000:ℚ)+(2:ℚ)*(2:ℚ)*(31999/6400000000:ℚ)+(1:ℚ)*(1:ℚ)*(31999/6400000000:ℚ))=(1/40000:ℚ)

private theorem check111 : claim111 := by
  unfold claim111
  decide +kernel

def claim112 : Prop :=
  ((1:ℚ)*(1:ℚ)+(2:ℚ)*(1:ℚ))=(3:ℚ)

private theorem check112 : claim112 := by
  unfold claim112
  decide +kernel

def claim113 : Prop :=
  ((-2:ℚ)*(1:ℚ)+(1:ℚ)*(1:ℚ))=(-1:ℚ)

private theorem check113 : claim113 := by
  unfold claim113
  decide +kernel

def claim114 : Prop :=
  ((1/1280000000:ℚ)*(1:ℚ)^2+(1/1280000000:ℚ)*(1:ℚ)^2+(31999/6400000000:ℚ)*(3:ℚ)^2+(31999/6400000000:ℚ)*(-1:ℚ)^2)=(1/20000:ℚ)

private theorem check114 : claim114 := by
  unfold claim114
  decide +kernel

def claim115 : Prop :=
  ((1/1280000000:ℚ)*(1:ℚ)^4+(1/1280000000:ℚ)*(1:ℚ)^4+(31999/6400000000:ℚ)*(3:ℚ)^4+(31999/6400000000:ℚ)*(-1:ℚ)^4)=(327991/800000000:ℚ)

private theorem check115 : claim115 := by
  unfold claim115
  decide +kernel

def claim116 : Prop :=
  (31999/204800000000000:ℚ)*((1:ℚ)*(1:ℚ)^2+(-1:ℚ)*(3:ℚ)^2)^2=(31999/3200000000000:ℚ)

private theorem check116 : claim116 := by
  unfold claim116
  decide +kernel

def claim117 : Prop :=
  (31999/204800000000000:ℚ)*((1:ℚ)*(1:ℚ)^2+(-1:ℚ)*(-1:ℚ)^2)^2=(0:ℚ)

private theorem check117 : claim117 := by
  unfold claim117
  decide +kernel

def claim118 : Prop :=
  (1/20000:ℚ)^2=8*(1/32004:ℚ)*((1/1280000000:ℚ)+(1/1280000000:ℚ)+(31999/6400000000:ℚ)+(31999/6400000000:ℚ)) ∧
  (327991/800000000:ℚ)+((31999/3200000000000:ℚ)+(0:ℚ))=8*(1311995999/25600000000000:ℚ) ∧
  0<(1/32004:ℚ) ∧ (1/32004:ℚ)≤(1311995999/25600000000000:ℚ)

private theorem check118 : claim118 := by
  unfold claim118
  decide +kernel

def claim119 : Prop :=
  ((1:ℚ)*(1:ℚ)+(1:ℚ)*(-1:ℚ))=0

private theorem check119 : claim119 := by
  unfold claim119
  decide +kernel

def claim120 : Prop :=
  ((1:ℚ)*(1:ℚ)+(-1:ℚ)*(2:ℚ)+(-1:ℚ)*(-1:ℚ))=0 ∧
  ((3:ℚ)*(1:ℚ)+(-1:ℚ)*(1:ℚ)+(-1:ℚ)*(2:ℚ))=0

private theorem check120 : claim120 := by
  unfold claim120
  decide +kernel

def claim121 : Prop :=
  ((3:ℚ)*(1:ℚ)+(-1:ℚ)*(2:ℚ)+(1:ℚ)*(-1:ℚ))=0

private theorem check121 : claim121 := by
  unfold claim121
  decide +kernel

def claim122 : Prop :=
  0<(31999/204800000000000:ℚ) ∧ (31999/204800000000000:ℚ)*((1:ℚ)*(1:ℚ)/(1/1280000000:ℚ)+(-2:ℚ)*(-2:ℚ)/(1/1280000000:ℚ)+(1:ℚ)*(1:ℚ)/(31999/6400000000:ℚ))=1

private theorem check122 : claim122 := by
  unfold claim122
  decide +kernel

def claim123 : Prop :=
  0<(31999/204800000000000:ℚ) ∧ (31999/204800000000000:ℚ)*((2:ℚ)*(2:ℚ)/(1/1280000000:ℚ)+(1:ℚ)*(1:ℚ)/(1/1280000000:ℚ)+(-1:ℚ)*(-1:ℚ)/(31999/6400000000:ℚ))=1

private theorem check123 : claim123 := by
  unfold claim123
  decide +kernel

def claim124 : Prop :=
  (31999/204800000000000:ℚ)*((1:ℚ)*(1:ℚ)/(1/1280000000:ℚ)+(-2:ℚ)*(-2:ℚ)/(1/1280000000:ℚ)+(1:ℚ)*(1:ℚ)/(31999/6400000000:ℚ))=(1:ℚ)

private theorem check124 : claim124 := by
  unfold claim124
  decide +kernel

def claim125 : Prop :=
  (31999/204800000000000:ℚ)*((1:ℚ)*(2:ℚ)/(1/1280000000:ℚ)+(-2:ℚ)*(1:ℚ)/(1/1280000000:ℚ))=(0:ℚ)

private theorem check125 : claim125 := by
  unfold claim125
  decide +kernel

def claim126 : Prop :=
  (31999/204800000000000:ℚ)*((2:ℚ)*(1:ℚ)/(1/1280000000:ℚ)+(1:ℚ)*(-2:ℚ)/(1/1280000000:ℚ))=(0:ℚ)

private theorem check126 : claim126 := by
  unfold claim126
  decide +kernel

def claim127 : Prop :=
  (31999/204800000000000:ℚ)*((2:ℚ)*(2:ℚ)/(1/1280000000:ℚ)+(1:ℚ)*(1:ℚ)/(1/1280000000:ℚ)+(-1:ℚ)*(-1:ℚ)/(31999/6400000000:ℚ))=(1:ℚ)

private theorem check127 : claim127 := by
  unfold claim127
  decide +kernel

def claim128 : Prop :=
  ((1:ℚ)*(1:ℚ)*(1/1280000000:ℚ)+(2:ℚ)*(2:ℚ)*(31999/6400000000:ℚ)+(-1:ℚ)*(-1:ℚ)*(31999/6400000000:ℚ))=(1/40000:ℚ)

private theorem check128 : claim128 := by
  unfold claim128
  decide +kernel

def claim129 : Prop :=
  ((2:ℚ)*(1:ℚ)*(31999/6400000000:ℚ)+(-1:ℚ)*(2:ℚ)*(31999/6400000000:ℚ))=(0:ℚ)

private theorem check129 : claim129 := by
  unfold claim129
  decide +kernel

def claim130 : Prop :=
  ((1:ℚ)*(2:ℚ)*(31999/6400000000:ℚ)+(2:ℚ)*(-1:ℚ)*(31999/6400000000:ℚ))=(0:ℚ)

private theorem check130 : claim130 := by
  unfold claim130
  decide +kernel

def claim131 : Prop :=
  ((1:ℚ)*(1:ℚ)*(1/1280000000:ℚ)+(1:ℚ)*(1:ℚ)*(31999/6400000000:ℚ)+(2:ℚ)*(2:ℚ)*(31999/6400000000:ℚ))=(1/40000:ℚ)

private theorem check131 : claim131 := by
  unfold claim131
  decide +kernel

def claim132 : Prop :=
  ((2:ℚ)*(1:ℚ)+(1:ℚ)*(1:ℚ))=(3:ℚ)

private theorem check132 : claim132 := by
  unfold claim132
  decide +kernel

def claim133 : Prop :=
  ((-1:ℚ)*(1:ℚ)+(2:ℚ)*(1:ℚ))=(1:ℚ)

private theorem check133 : claim133 := by
  unfold claim133
  decide +kernel

def claim134 : Prop :=
  ((1/1280000000:ℚ)*(1:ℚ)^2+(1/1280000000:ℚ)*(1:ℚ)^2+(31999/6400000000:ℚ)*(3:ℚ)^2+(31999/6400000000:ℚ)*(1:ℚ)^2)=(1/20000:ℚ)

private theorem check134 : claim134 := by
  unfold claim134
  decide +kernel

def claim135 : Prop :=
  ((1/1280000000:ℚ)*(1:ℚ)^4+(1/1280000000:ℚ)*(1:ℚ)^4+(31999/6400000000:ℚ)*(3:ℚ)^4+(31999/6400000000:ℚ)*(1:ℚ)^4)=(327991/800000000:ℚ)

private theorem check135 : claim135 := by
  unfold claim135
  decide +kernel

def claim136 : Prop :=
  (31999/204800000000000:ℚ)*((1:ℚ)*(1:ℚ)^2+(-1:ℚ)*(1:ℚ)^2)^2=(0:ℚ)

private theorem check136 : claim136 := by
  unfold claim136
  decide +kernel

def claim137 : Prop :=
  (327991/800000000:ℚ)+((0:ℚ)+(31999/3200000000000:ℚ))=8*(1311995999/25600000000000:ℚ)

private theorem check137 : claim137 := by
  unfold claim137
  decide +kernel

def claim138 : Prop :=
  6+2=8 ∧ 0<6

private theorem check138 : claim138 := by
  unfold claim138
  decide +kernel

def claim139 : Prop :=
  7+2=9 ∧ 0<7

private theorem check139 : claim139 := by
  unfold claim139
  decide +kernel

def claim140 : Prop :=
  4+2=6 ∧ 0<4

private theorem check140 : claim140 := by
  unfold claim140
  decide +kernel

def claim141 : Prop :=
  5+2=7 ∧ 0<5

private theorem check141 : claim141 := by
  unfold claim141
  decide +kernel

theorem constraints : (((((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ claim7))) ∧ (((claim8 ∧ claim9) ∧ (claim10 ∧ claim11)) ∧ ((claim12 ∧ claim13) ∧ (claim14 ∧ (claim15 ∧ claim16))))) ∧ ((((claim17 ∧ claim18) ∧ (claim19 ∧ claim20)) ∧ ((claim21 ∧ claim22) ∧ (claim23 ∧ (claim24 ∧ claim25)))) ∧ (((claim26 ∧ claim27) ∧ (claim28 ∧ claim29)) ∧ ((claim30 ∧ claim31) ∧ (claim32 ∧ (claim33 ∧ claim34)))))) ∧ (((((claim35 ∧ claim36) ∧ (claim37 ∧ claim38)) ∧ ((claim39 ∧ claim40) ∧ (claim41 ∧ (claim42 ∧ claim43)))) ∧ (((claim44 ∧ claim45) ∧ (claim46 ∧ claim47)) ∧ ((claim48 ∧ claim49) ∧ (claim50 ∧ (claim51 ∧ claim52))))) ∧ ((((claim53 ∧ claim54) ∧ (claim55 ∧ claim56)) ∧ ((claim57 ∧ claim58) ∧ (claim59 ∧ (claim60 ∧ claim61)))) ∧ (((claim62 ∧ claim63) ∧ (claim64 ∧ claim65)) ∧ ((claim66 ∧ claim67) ∧ (claim68 ∧ (claim69 ∧ claim70))))))) ∧ ((((((claim71 ∧ claim72) ∧ (claim73 ∧ claim74)) ∧ ((claim75 ∧ claim76) ∧ (claim77 ∧ claim78))) ∧ (((claim79 ∧ claim80) ∧ (claim81 ∧ claim82)) ∧ ((claim83 ∧ claim84) ∧ (claim85 ∧ (claim86 ∧ claim87))))) ∧ ((((claim88 ∧ claim89) ∧ (claim90 ∧ claim91)) ∧ ((claim92 ∧ claim93) ∧ (claim94 ∧ (claim95 ∧ claim96)))) ∧ (((claim97 ∧ claim98) ∧ (claim99 ∧ claim100)) ∧ ((claim101 ∧ claim102) ∧ (claim103 ∧ (claim104 ∧ claim105)))))) ∧ (((((claim106 ∧ claim107) ∧ (claim108 ∧ claim109)) ∧ ((claim110 ∧ claim111) ∧ (claim112 ∧ (claim113 ∧ claim114)))) ∧ (((claim115 ∧ claim116) ∧ (claim117 ∧ claim118)) ∧ ((claim119 ∧ claim120) ∧ (claim121 ∧ (claim122 ∧ claim123))))) ∧ ((((claim124 ∧ claim125) ∧ (claim126 ∧ claim127)) ∧ ((claim128 ∧ claim129) ∧ (claim130 ∧ (claim131 ∧ claim132)))) ∧ (((claim133 ∧ claim134) ∧ (claim135 ∧ claim136)) ∧ ((claim137 ∧ claim138) ∧ (claim139 ∧ (claim140 ∧ claim141)))))))) :=
  ⟨⟨⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, check7⟩⟩⟩, ⟨⟨⟨check8, check9⟩, ⟨check10, check11⟩⟩, ⟨⟨check12, check13⟩, ⟨check14, ⟨check15, check16⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check17, check18⟩, ⟨check19, check20⟩⟩, ⟨⟨check21, check22⟩, ⟨check23, ⟨check24, check25⟩⟩⟩⟩, ⟨⟨⟨check26, check27⟩, ⟨check28, check29⟩⟩, ⟨⟨check30, check31⟩, ⟨check32, ⟨check33, check34⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check35, check36⟩, ⟨check37, check38⟩⟩, ⟨⟨check39, check40⟩, ⟨check41, ⟨check42, check43⟩⟩⟩⟩, ⟨⟨⟨check44, check45⟩, ⟨check46, check47⟩⟩, ⟨⟨check48, check49⟩, ⟨check50, ⟨check51, check52⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check53, check54⟩, ⟨check55, check56⟩⟩, ⟨⟨check57, check58⟩, ⟨check59, ⟨check60, check61⟩⟩⟩⟩, ⟨⟨⟨check62, check63⟩, ⟨check64, check65⟩⟩, ⟨⟨check66, check67⟩, ⟨check68, ⟨check69, check70⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨check71, check72⟩, ⟨check73, check74⟩⟩, ⟨⟨check75, check76⟩, ⟨check77, check78⟩⟩⟩, ⟨⟨⟨check79, check80⟩, ⟨check81, check82⟩⟩, ⟨⟨check83, check84⟩, ⟨check85, ⟨check86, check87⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check88, check89⟩, ⟨check90, check91⟩⟩, ⟨⟨check92, check93⟩, ⟨check94, ⟨check95, check96⟩⟩⟩⟩, ⟨⟨⟨check97, check98⟩, ⟨check99, check100⟩⟩, ⟨⟨check101, check102⟩, ⟨check103, ⟨check104, check105⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check106, check107⟩, ⟨check108, check109⟩⟩, ⟨⟨check110, check111⟩, ⟨check112, ⟨check113, check114⟩⟩⟩⟩, ⟨⟨⟨check115, check116⟩, ⟨check117, check118⟩⟩, ⟨⟨check119, check120⟩, ⟨check121, ⟨check122, check123⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check124, check125⟩, ⟨check126, check127⟩⟩, ⟨⟨check128, check129⟩, ⟨check130, ⟨check131, check132⟩⟩⟩⟩, ⟨⟨⟨check133, check134⟩, ⟨check135, check136⟩⟩, ⟨⟨check137, check138⟩, ⟨check139, ⟨check140, check141⟩⟩⟩⟩⟩⟩⟩⟩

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
