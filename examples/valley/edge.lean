-- Enumeration, the coordinate map, Smith factors and spectral reduction are external.
-- Check the relations, lost angles, Gram identities and quartic departure coefficient.
import PhysicsCAS.Valley

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

def claim0 : Prop :=
  4≤16 ∧ 16%2=0

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  2+2=4

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  ((-64:ℚ)*(1:ℚ)+(1:ℚ)*(64:ℚ))=0

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  ((-64:ℚ)*(1/128:ℚ))=(-1:ℚ)+(1/2:ℚ)

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  0<(1/2:ℚ) ∧ (1/2:ℚ)<1

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  0<(3:ℚ) ∧
  0<(4:ℚ)

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  0<(1:ℚ) ∧ (1:ℚ)≤1 ∧ 1≤(1:ℚ)

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  (1:ℚ)≤(1:ℚ) ∧ (1:ℚ)≤(1:ℚ)

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  ((1:ℚ)*(1:ℚ)*(3:ℚ)+(64:ℚ)*(64:ℚ)*(4:ℚ))=(16387:ℚ)

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

def claim9 : Prop :=
  ((1:ℚ)*(-1:ℚ))=(-1:ℚ)

private theorem check9 : claim9 := by
  unfold claim9
  decide +kernel

def claim10 : Prop :=
  ((64:ℚ)*(-1:ℚ))=(-64:ℚ)

private theorem check10 : claim10 := by
  unfold claim10
  decide +kernel

def claim11 : Prop :=
  ((3:ℚ)*(-1:ℚ)^2+(4:ℚ)*(-64:ℚ)^2)=(16387:ℚ)

private theorem check11 : claim11 := by
  unfold claim11
  decide +kernel

def claim12 : Prop :=
  ((3:ℚ)*(-1:ℚ)^4+(4:ℚ)*(-64:ℚ)^4)=(67108867:ℚ)

private theorem check12 : claim12 := by
  unfold claim12
  decide +kernel

def claim13 : Prop :=
  (16387:ℚ)^2=8*(38361967/8:ℚ)*((3:ℚ)+(4:ℚ)) ∧
  (67108867:ℚ)+((0:ℚ))=8*(67108867/8:ℚ) ∧
  0<(38361967/8:ℚ) ∧ (38361967/8:ℚ)≤(67108867/8:ℚ)

private theorem check13 : claim13 := by
  unfold claim13
  decide +kernel

theorem constraints : (((claim0 ∧ (claim1 ∧ claim2)) ∧ ((claim3 ∧ claim4) ∧ (claim5 ∧ claim6))) ∧ ((claim7 ∧ (claim8 ∧ claim9)) ∧ ((claim10 ∧ claim11) ∧ (claim12 ∧ claim13)))) :=
  ⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨⟨check3, check4⟩, ⟨check5, check6⟩⟩⟩, ⟨⟨check7, ⟨check8, check9⟩⟩, ⟨⟨check10, check11⟩, ⟨check12, check13⟩⟩⟩⟩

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
