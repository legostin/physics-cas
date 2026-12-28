-- Response boxes, mixtures, upper bounds and measurement bands.
-- Input compilation, search, rounding tolerance and catalog ranking are external.
import PhysicsCAS.Assay

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxRecDepth 10000

def claim0 : Prop :=
  0 < (1:ℚ)

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  ((1:ℚ)*(1:ℚ))-(1:ℚ)*(1:ℚ)=(0:ℚ) ∧
  ((0:ℚ))-(1:ℚ)*(0:ℚ)=(0:ℚ)

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  (0:ℚ)*(-2:ℚ) ≤ (0:ℚ)*(-1:ℚ)

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  0 ≤ ((0:ℚ))

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  (0:ℚ)*(-1:ℚ) ≤ (0:ℚ)*(1:ℚ)

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  0 ≤ (0:ℚ) ∧
  0 ≤ (0:ℚ) ∧
  (0:ℚ)=(0:ℚ) ∧ (0:ℚ)=(0:ℚ)

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  ((0:ℚ))-(0:ℚ)*(1:ℚ)=(0:ℚ) ∧
  ((0:ℚ))-(0:ℚ)*(0:ℚ)=(0:ℚ)

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  0 ≤ (1/2:ℚ) ∧
  0 ≤ (1/2:ℚ)

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  ((1/2:ℚ)*(1:ℚ)+(1/2:ℚ)*(1:ℚ)) = 1

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

def claim9 : Prop :=
  ((1/2:ℚ)*(1/2:ℚ)+(1/2:ℚ)*(-1/2:ℚ))=(0:ℚ) ∧
  (0:ℚ) ≤ (0:ℚ) ∧
  (0:ℚ) ≤ (0:ℚ)

private theorem check9 : claim9 := by
  unfold claim9
  decide +kernel

def claim10 : Prop :=
  ((0:ℚ))=(0:ℚ) ∧
  (0:ℚ) ≤ (0:ℚ) ∧
  (0:ℚ) ≤ (0:ℚ)

private theorem check10 : claim10 := by
  unfold claim10
  decide +kernel

def claim11 : Prop :=
  ((1/2:ℚ)*(-1:ℚ)+(1/2:ℚ)*(1:ℚ))=(0:ℚ) ∧
  (0:ℚ) ≤ (0:ℚ) ∧
  (0:ℚ) ≤ (0:ℚ)

private theorem check11 : claim11 := by
  unfold claim11
  decide +kernel

def claim12 : Prop :=
  (0:ℚ)-(0:ℚ)=(0:ℚ)

private theorem check12 : claim12 := by
  unfold claim12
  decide +kernel

def claim13 : Prop :=
  0 ≤ (0:ℚ) ∧
  0 ≤ (0:ℚ) ∧
  (0:ℚ)+(0:ℚ)=(0:ℚ)

private theorem check13 : claim13 := by
  unfold claim13
  decide +kernel

def claim14 : Prop :=
  0 ≤ (1:ℚ) ∧
  0 ≤ (1:ℚ)

private theorem check14 : claim14 := by
  unfold claim14
  decide +kernel

def claim15 : Prop :=
  1 ≤ ((1:ℚ)*(1:ℚ))

private theorem check15 : claim15 := by
  unfold claim15
  decide +kernel

def claim16 : Prop :=
  ((1:ℚ)*(1/2:ℚ)+(1:ℚ)*(-1/2:ℚ))=(0:ℚ) ∧
  (0:ℚ) ≤ (0:ℚ) ∧
  (0:ℚ) ≤ (0:ℚ)

private theorem check16 : claim16 := by
  unfold claim16
  decide +kernel

def claim17 : Prop :=
  ((1:ℚ)*(-1:ℚ)+(1:ℚ)*(1:ℚ))=(0:ℚ) ∧
  (0:ℚ) ≤ (0:ℚ) ∧
  (0:ℚ) ≤ (0:ℚ)

private theorem check17 : claim17 := by
  unfold claim17
  decide +kernel

def claim18 : Prop :=
  2*(0:ℚ)=(0:ℚ) ∧
  (1/2:ℚ)+(1/2:ℚ)=1 ∧
  0 < (1/2:ℚ) ∧
  0 < (1/2:ℚ)

private theorem check18 : claim18 := by
  unfold claim18
  decide +kernel

def claim19 : Prop :=
  -(0:ℚ) ≤ (0:ℚ) ∧
  (0:ℚ) ≤ (0:ℚ)

private theorem check19 : claim19 := by
  unfold claim19
  decide +kernel

def claim20 : Prop :=
  (1/2:ℚ)*(((1/2:ℚ)*(1:ℚ)+(1:ℚ)*(-1:ℚ))+(0:ℚ))-(1/2:ℚ)*(((1/2:ℚ)*(1:ℚ)+(1:ℚ)*(-1:ℚ))+(0:ℚ))=(0:ℚ)

private theorem check20 : claim20 := by
  unfold claim20
  decide +kernel

def claim21 : Prop :=
  (1/2:ℚ)*(((0:ℚ))+(0:ℚ))-(1/2:ℚ)*(((0:ℚ))+(0:ℚ))=(0:ℚ)

private theorem check21 : claim21 := by
  unfold claim21
  decide +kernel

def claim22 : Prop :=
  (1/2:ℚ)*(((1:ℚ)*(1:ℚ))+(0:ℚ))-(1/2:ℚ)*(((1:ℚ)*(1:ℚ))+(0:ℚ))=(0:ℚ)

private theorem check22 : claim22 := by
  unfold claim22
  decide +kernel

theorem constraints : ((((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) ∧ ((claim5 ∧ (claim6 ∧ claim7)) ∧ (claim8 ∧ (claim9 ∧ claim10)))) ∧ (((claim11 ∧ (claim12 ∧ claim13)) ∧ (claim14 ∧ (claim15 ∧ claim16))) ∧ ((claim17 ∧ (claim18 ∧ claim19)) ∧ (claim20 ∧ (claim21 ∧ claim22))))) :=
  ⟨⟨⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩, ⟨⟨check5, ⟨check6, check7⟩⟩, ⟨check8, ⟨check9, check10⟩⟩⟩⟩, ⟨⟨⟨check11, ⟨check12, check13⟩⟩, ⟨check14, ⟨check15, check16⟩⟩⟩, ⟨⟨check17, ⟨check18, check19⟩⟩, ⟨check20, ⟨check21, check22⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms AssayLaw.band
#print axioms AssayLaw.vertices
#print axioms AssayLaw.factor
#print axioms AssayLaw.cancel
#print axioms AssayLaw.sameSign
#print axioms AssayLaw.opposite
#print axioms AssayLaw.drift
#print axioms AssayLaw.share
#print axioms AssayLaw.commute
#print axioms AssayLaw.dual
#print axioms AssayLaw.rescale
#print axioms AssayLaw.center
#print axioms AssayLaw.disguise
#print axioms AssayLaw.identical
#print axioms AssayLaw.chargeError
#print axioms AssayLaw.massError
#print axioms AssayLaw.affine
#print axioms AssayLaw.endpoint
#print axioms AssayLaw.rays
#print axioms AssayLaw.crossing
#print axioms AssayLaw.orient
#print axioms AssayLaw.exclude
