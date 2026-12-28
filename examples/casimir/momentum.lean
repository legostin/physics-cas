-- Conditional mass comparisons. CODATA and the spectral bounds are input data.
import PhysicsCAS.Casimir

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  5 ≤ (7:ℕ) ∧
  (28949795900971313787343491205793131/1562500000000000000000000000000000:ℚ)^4*(1/200:ℚ)^2 < (121/10:ℚ)^4

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  (1864954903898550429348668819844447819/100000000000000000000000000000000000:ℚ)^4*(1/200:ℚ)^2 < (121/10:ℚ)^4

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  5 ≤ (5:ℕ) ∧
  (24187630557021213905204398660574641/2000000000000000000000000000000000:ℚ)^4*(1/200:ℚ)^0 < (121/10:ℚ)^4

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  (420286448301890124016232697214397831/100000000000000000000000000000000000:ℚ)^4*(1/200:ℚ)^0 < (121/10:ℚ)^4

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  (52262275827754567175024833721868621/12500000000000000000000000000000000:ℚ)^4*(1/200:ℚ)^0 < (121/10:ℚ)^4

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  (18839902727951048473563951672314707/1562500000000000000000000000000000:ℚ)^4*(1/200:ℚ)^0 < (121/10:ℚ)^4

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  (932478010689939439463971906328869249/50000000000000000000000000000000000:ℚ)^4*(1/200:ℚ)^2 < (121/10:ℚ)^4

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  (9743679956712588097620041998021261/2000000000000000000000000000000000:ℚ)^4*(1/200:ℚ)^0 < (121/10:ℚ)^4

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  (484600531147121963448872435618006057/100000000000000000000000000000000000:ℚ)^4*(1/200:ℚ)^0 < (121/10:ℚ)^4

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

def claim9 : Prop :=
  0 < (6706000233291661/100000000000000000000:ℚ) ∧
  (6706000233291661/100000000000000000000:ℚ) ≤ (1/200:ℚ) ∧
  ((121/10:ℚ)*200000000)^4*(6706000233291661/100000000000000000000:ℚ)^5 ≤ 14686^4 ∧
  (14686:ℚ) < 32000

private theorem check9 : claim9 := by
  unfold claim9
  decide +kernel

def claim10 : Prop :=
  0 < (11278286707919/7812500000000000:ℚ) ∧
  (11278286707919/7812500000000000:ℚ) ≤ (1/200:ℚ) ∧
  ((121/10:ℚ)*2000000)^4*(11278286707919/7812500000000000:ℚ)^5 ≤ 6810^4 ∧
  (6810:ℚ) < 32000

private theorem check10 : claim10 := by
  unfold claim10
  decide +kernel

def claim11 : Prop :=
  0 < (6699294233058369339/100000000000000000000000:ℚ) ∧
  (6699294233058369339/100000000000000000000000:ℚ) ≤ (1/200:ℚ) ∧
  ((121/10:ℚ)*200000000)^4*(6699294233058369339/100000000000000000000000:ℚ)^5 ≤ 14668^4 ∧
  (14668:ℚ) < 32000

private theorem check11 : claim11 := by
  unfold claim11
  decide +kernel

def claim12 : Prop :=
  0 < (1183298157584359/1000000000000000000:ℚ) ∧
  (1183298157584359/1000000000000000000:ℚ) ≤ (1/200:ℚ) ∧
  ((121/10:ℚ)*2700000)^4*(1183298157584359/1000000000000000000:ℚ)^5 ≤ 7170^4 ∧
  (7170:ℚ) < 32000

private theorem check12 : claim12 := by
  unfold claim12
  decide +kernel

def claim13 : Prop :=
  0 < (389081198973821/125000000000000000000:ℚ) ∧
  (389081198973821/125000000000000000000:ℚ) ≤ (1/200:ℚ) ∧
  ((121/10:ℚ)*20000000000)^4*(389081198973821/125000000000000000000:ℚ)^5 ≤ 31640^4 ∧
  (31640:ℚ) < 32000

private theorem check13 : claim13 := by
  unfold claim13
  decide +kernel

def claim14 : Prop :=
  0 < (3133680616175083/5000000000000000000:ℚ) ∧
  (3133680616175083/5000000000000000000:ℚ) ≤ (1/200:ℚ) ∧
  ((121/10:ℚ)*7000000)^4*(3133680616175083/5000000000000000000:ℚ)^5 ≤ 8400^4 ∧
  (8400:ℚ) < 32000

private theorem check14 : claim14 := by
  unfold claim14
  decide +kernel

def claim15 : Prop :=
  0 < (67066708333149901661/1000000000000000000000000:ℚ) ∧
  (67066708333149901661/1000000000000000000000000:ℚ) ≤ (1/200:ℚ) ∧
  ((121/10:ℚ)*200000000)^4*(67066708333149901661/1000000000000000000000000:ℚ)^5 ≤ 14688^4 ∧
  (14688:ℚ) < 32000

private theorem check15 : claim15 := by
  unfold claim15
  decide +kernel

def claim16 : Prop :=
  0 < (1444761435837027/1000000000000000000:ℚ) ∧
  (1444761435837027/1000000000000000000:ℚ) ≤ (1/200:ℚ) ∧
  ((121/10:ℚ)*2000000)^4*(1444761435837027/1000000000000000000:ℚ)^5 ≤ 6817^4 ∧
  (6817:ℚ) < 32000

private theorem check16 : claim16 := by
  unfold claim16
  decide +kernel

def claim17 : Prop :=
  0 < (6712706233524952661/100000000000000000000000:ℚ) ∧
  (6712706233524952661/100000000000000000000000:ℚ) ≤ (1/200:ℚ) ∧
  ((121/10:ℚ)*200000000)^4*(6712706233524952661/100000000000000000000000:ℚ)^5 ≤ 14705^4 ∧
  (14705:ℚ) < 32000

private theorem check17 : claim17 := by
  unfold claim17
  decide +kernel

def claim18 : Prop :=
  32000 < 1000000*((51099895069/100000000000:ℚ)-10*(1/6250000000:ℚ))

private theorem check18 : claim18 := by
  unfold claim18
  decide +kernel

theorem constraints : ((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ (claim7 ∧ claim8)))) ∧ (((claim9 ∧ claim10) ∧ (claim11 ∧ (claim12 ∧ claim13))) ∧ ((claim14 ∧ claim15) ∧ (claim16 ∧ (claim17 ∧ claim18))))) :=
  ⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, ⟨check7, check8⟩⟩⟩⟩, ⟨⟨⟨check9, check10⟩, ⟨check11, ⟨check12, check13⟩⟩⟩, ⟨⟨check14, check15⟩, ⟨check16, ⟨check17, check18⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
