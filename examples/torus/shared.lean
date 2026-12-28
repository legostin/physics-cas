-- Polynomial identities and arithmetic after compiling the group and targets.
-- Enumeration, field reduction and physical interpretation remain external.
import PhysicsCAS.Torus

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxRecDepth 12000
open Matrix

def claim0 : Prop :=
  ∀ z : ℂ, ((1)*z^0+(1)*z^4)=0 → ((2)*z^0+(1)*z^4)=1

private theorem check0 : claim0 := by
  unfold claim0
  intro z h
  linear_combination ((1)*z^0) * h

def claim1 : Prop :=
  ∀ z : ℂ, ((1)*z^0+(1)*z^4)=0 → ((1)*z^0+(2)*z^4)=-1

private theorem check1 : claim1 := by
  unfold claim1
  intro z h
  linear_combination ((2)*z^0) * h

def claim2 : Prop :=
  0 ∈ ([0, 1, 4] : List ℕ)

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  0 ∈ ([0, 4, 5] : List ℕ)

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  ∀ z : ℂ, ((1)*z^0+(1)*z^4)=0 → ((1)*z^0)=1

private theorem check4 : claim4 := by
  unfold claim4
  intro z h
  ring

def claim5 : Prop :=
  ∀ z : ℂ, ((1)*z^0+(1)*z^4)=0 → ((1)*z^4)=-1

private theorem check5 : claim5 := by
  unfold claim5
  intro z h
  linear_combination ((1)*z^0) * h

def claim6 : Prop :=
  ¬ ((0:ℤ) % 2 = 0 ∧ ((1:ℤ)*2+(0)*2) % 8 = 0) ∧
  ¬ ((1:ℤ) % 2 = 0 ∧ ((0:ℤ)*2+(1)*2) % 8 = 0) ∧
  ¬ ((0:ℤ) % 2 = 0 ∧ ((2:ℤ)*2+(0)*2) % 8 = 0) ∧
  ¬ ((2:ℤ) % 2 = 0 ∧ ((0:ℤ)*2+(2)*2) % 8 = 0) ∧
  ¬ ((1:ℤ) % 2 = 0 ∧ ((1:ℤ)*2+(1)*2) % 8 = 0) ∧
  ¬ ((-1:ℤ) % 2 = 0 ∧ ((1:ℤ)*2+(-1)*2) % 8 = 0)

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  ((0:ℤ) % 2 = 0 ∧ ((4:ℤ)*2+(0)*2) % 8 = 0) ∧
  |(4:ℤ)| + |(0:ℤ)| = 4

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  0 < (1/40000:ℚ) ∧
  8*(1/40000:ℚ)^2/8=(1/1600000000:ℚ) ∧
  (1/1600000000:ℚ)+(39999/1600000000:ℚ)=(1/40000:ℚ) ∧
  (39999/1600000000:ℚ) > 0

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

def claim9 : Prop :=
  ¬ ((0:ℤ) % 1 = 0 ∧ ((1:ℤ)*1+(0)*2) % 8 = 0) ∧
  ¬ ((1:ℤ) % 1 = 0 ∧ ((0:ℤ)*1+(1)*2) % 8 = 0) ∧
  ¬ ((0:ℤ) % 1 = 0 ∧ ((2:ℤ)*1+(0)*2) % 8 = 0) ∧
  ¬ ((2:ℤ) % 1 = 0 ∧ ((0:ℤ)*1+(2)*2) % 8 = 0) ∧
  ¬ ((1:ℤ) % 1 = 0 ∧ ((1:ℤ)*1+(1)*2) % 8 = 0) ∧
  ¬ ((-1:ℤ) % 1 = 0 ∧ ((1:ℤ)*1+(-1)*2) % 8 = 0)

private theorem check9 : claim9 := by
  unfold claim9
  decide +kernel

def claim10 : Prop :=
  ((-1:ℤ) % 1 = 0 ∧ ((2:ℤ)*1+(-1)*2) % 8 = 0) ∧
  |(2:ℤ)| + |(-1:ℤ)| = 3

private theorem check10 : claim10 := by
  unfold claim10
  decide +kernel

def claim11 : Prop :=
  ((0:ℤ) % 2 = 0 ∧ ((8:ℤ)*2+(0)*2) % 8 = 0) ∧
  ((-2:ℤ) % 2 = 0 ∧ ((2:ℤ)*2+(-2)*2) % 8 = 0) ∧
  ((-2:ℤ) % 2 = 0 ∧ ((2:ℤ)*2+(-2)*2) % 8 = 0)

private theorem check11 : claim11 := by
  unfold claim11
  decide +kernel

def claim12 : Prop :=
  0 < (39999/6400000000:ℚ) ∧
  8*1^2*(39999/6400000000:ℚ)=2*(39999/1600000000:ℚ)

private theorem check12 : claim12 := by
  unfold claim12
  decide +kernel

def claim13 : Prop :=
  0 < (39999/25600000000:ℚ) ∧
  8*2^2*(39999/25600000000:ℚ)=2*(39999/1600000000:ℚ)

private theorem check13 : claim13 := by
  unfold claim13
  decide +kernel

theorem constraints : (((claim0 ∧ (claim1 ∧ claim2)) ∧ ((claim3 ∧ claim4) ∧ (claim5 ∧ claim6))) ∧ ((claim7 ∧ (claim8 ∧ claim9)) ∧ ((claim10 ∧ claim11) ∧ (claim12 ∧ claim13)))) :=
  ⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨⟨check3, check4⟩, ⟨check5, check6⟩⟩⟩, ⟨⟨check7, ⟨check8, check9⟩⟩, ⟨⟨check10, check11⟩, ⟨check12, check13⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms ShieldLaw.cancel
#print axioms TorusLaw.common
#print axioms TorusLaw.mass
#print axioms TorusLaw.gauge
#print axioms TorusLaw.distinct
#print axioms TorusLaw.product
#print axioms TorusLaw.squareSum
#print axioms TorusLaw.cross
#print axioms TorusLaw.pullback
#print axioms TorusLaw.metric
#print axioms TorusLaw.impossible
#print axioms TorusLaw.positive
#print axioms TorusLaw.five
#print axioms TorusLaw.line
#print axioms TorusLaw.dimension
#print axioms TorusLaw.flatJet
#print axioms TorusLaw.peak
#print axioms TorusLaw.truncation
#print axioms TorusLaw.deficit
#print axioms TorusLaw.cubic
#print axioms TorusLaw.descent
#print axioms TorusLaw.collapse
#print axioms TorusLaw.conjugate
#print axioms TorusLaw.odd
#print axioms TorusLaw.coprime
