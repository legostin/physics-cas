-- Polynomial identities and arithmetic after compiling the group and targets.
-- Enumeration, field reduction and physical interpretation remain external.
import PhysicsCAS.Torus

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxRecDepth 12000
open Matrix

def ex : Fin 8 → ℕ := ![0, 1, 2, 3, 4, 5, 6, 7]
def ey : Fin 8 → ℕ := ![0, 3, 6, 1, 4, 7, 2, 5]

def claim0 : Prop :=
  ∀ (z : ℂ), IsPrimitiveRoot z 8 → ∀ w : Fin 8 → ℤ, (∑ i, (w i:ℂ)*z^(ex i))=1 → (∑ i, (w i:ℂ)*z^(ey i))=-1 → False

private theorem check0 : claim0 := by
  unfold claim0
  intro z hz w hx hy
  exact TorusLaw.conjugate (k:=3) (by decide) hz (by decide +kernel) w ex ey (by decide +kernel) hx hy

def claim1 : Prop :=
  ¬ ((0:ℤ) % 1 = 0 ∧ ((1:ℤ)*1+(0)*3) % 8 = 0) ∧
  ¬ ((1:ℤ) % 1 = 0 ∧ ((0:ℤ)*1+(1)*3) % 8 = 0) ∧
  ¬ ((0:ℤ) % 1 = 0 ∧ ((2:ℤ)*1+(0)*3) % 8 = 0) ∧
  ¬ ((2:ℤ) % 1 = 0 ∧ ((0:ℤ)*1+(2)*3) % 8 = 0) ∧
  ¬ ((1:ℤ) % 1 = 0 ∧ ((1:ℤ)*1+(1)*3) % 8 = 0) ∧
  ¬ ((-1:ℤ) % 1 = 0 ∧ ((1:ℤ)*1+(-1)*3) % 8 = 0)

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  ((-1:ℤ) % 1 = 0 ∧ ((3:ℤ)*1+(-1)*3) % 8 = 0) ∧
  |(3:ℤ)| + |(-1:ℤ)| = 4

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  0 < (1/40000:ℚ) ∧
  8*(1/40000:ℚ)^2/8=(1/1600000000:ℚ) ∧
  (1/1600000000:ℚ)+(39999/1600000000:ℚ)=(1/40000:ℚ) ∧
  (39999/1600000000:ℚ) > 0

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

theorem constraints : ((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) :=
  ⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩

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
