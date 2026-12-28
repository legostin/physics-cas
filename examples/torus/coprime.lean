-- Polynomial identities and arithmetic after compiling the group and targets.
-- Enumeration, field reduction and physical interpretation remain external.
import PhysicsCAS.Torus

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxRecDepth 12000
open Matrix

def claim0 : Prop :=
  ∀ z : ℂ, ((1)*z^0+(-1)*z^1+(1)*z^3+(-1)*z^4+(1)*z^5+(-1)*z^7+(1)*z^8)=0 → ((3)*z^0+(4)*z^5+(4)*z^10)=-1

private theorem check0 : claim0 := by
  unfold claim0
  intro z h
  linear_combination ((4)*z^0+(4)*z^1+(4)*z^2) * h

def claim1 : Prop :=
  ∀ z : ℂ, ((1)*z^0+(-1)*z^1+(1)*z^3+(-1)*z^4+(1)*z^5+(-1)*z^7+(1)*z^8)=0 → ((3)*z^0+(2)*z^3+(2)*z^6+(2)*z^9+(2)*z^12)=1

private theorem check1 : claim1 := by
  unfold claim1
  intro z h
  linear_combination ((2)*z^0+(2)*z^1+(2)*z^2+(2)*z^3+(2)*z^4) * h

def claim2 : Prop :=
  0 ∈ ([0, 1, 2, 5, 6, 8, 9, 10, 12, 13, 14] : List ℕ)

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  ∀ z : ℂ, ((1)*z^0+(-1)*z^1+(1)*z^3+(-1)*z^4+(1)*z^5+(-1)*z^7+(1)*z^8)=0 → ((-3)*z^0+(-4)*z^5+(-4)*z^10)=1

private theorem check3 : claim3 := by
  unfold claim3
  intro z h
  linear_combination ((-4)*z^0+(-4)*z^1+(-4)*z^2) * h

def claim4 : Prop :=
  ∀ z : ℂ, ((1)*z^0+(-1)*z^1+(1)*z^3+(-1)*z^4+(1)*z^5+(-1)*z^7+(1)*z^8)=0 → ((-3)*z^0+(-2)*z^3+(-2)*z^6+(-2)*z^9+(-2)*z^12)=-1

private theorem check4 : claim4 := by
  unfold claim4
  intro z h
  linear_combination ((-2)*z^0+(-2)*z^1+(-2)*z^2+(-2)*z^3+(-2)*z^4) * h

def claim5 : Prop :=
  (2:ℤ)*3+(-1)*5=1

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  ¬ ((0:ℤ) % 5 = 0 ∧ ((1:ℤ)*5+(0)*0) % 15 = 0) ∧
  ¬ ((1:ℤ) % 5 = 0 ∧ ((0:ℤ)*5+(1)*0) % 15 = 0) ∧
  ¬ ((0:ℤ) % 5 = 0 ∧ ((2:ℤ)*5+(0)*0) % 15 = 0) ∧
  ¬ ((2:ℤ) % 5 = 0 ∧ ((0:ℤ)*5+(2)*0) % 15 = 0) ∧
  ¬ ((1:ℤ) % 5 = 0 ∧ ((1:ℤ)*5+(1)*0) % 15 = 0) ∧
  ¬ ((-1:ℤ) % 5 = 0 ∧ ((1:ℤ)*5+(-1)*0) % 15 = 0)

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  ((0:ℤ) % 5 = 0 ∧ ((3:ℤ)*5+(0)*0) % 15 = 0) ∧
  |(3:ℤ)| + |(0:ℤ)| = 3

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  0 < (1/40000:ℚ) ∧
  15*(1/40000:ℚ)^2/8=(3/2560000000:ℚ) ∧
  (3/2560000000:ℚ)+(63997/2560000000:ℚ)=(1/40000:ℚ) ∧
  (63997/2560000000:ℚ) > 0

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

theorem constraints : (((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ (claim7 ∧ claim8)))) :=
  ⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, ⟨check7, check8⟩⟩⟩⟩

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
