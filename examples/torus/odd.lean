-- Polynomial identities and arithmetic after compiling the group and targets.
-- Enumeration, field reduction and physical interpretation remain external.
import PhysicsCAS.Torus

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxRecDepth 12000
open Matrix

def ex : Fin 12 → ℕ := ![0, 0, 0, 3, 3, 3, 6, 6, 6, 9, 9, 9]
def ey : Fin 12 → ℕ := ![0, 4, 8, 1, 5, 9, 2, 6, 10, 3, 7, 11]

def claim0 : Prop :=
  ∀ (z : ℂ), IsPrimitiveRoot z 12 → ∀ (F : Type) [Field F] [CharP F 3] [NeZero (4:F)] (u : F), IsPrimitiveRoot u 4 → (1:F) ≠ -1 → ∀ w : Fin 12 → ℤ, (∑ i, (w i:ℂ)*z^(ex i))=1 → (∑ i, (w i:ℂ)*z^(ey i))=-1 → False

private theorem check0 : claim0 := by
  unfold claim0
  intro z hz F _ _ _ u hu h2 w hx hy
  have : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
  exact TorusLaw.odd (a:=1) (p:=3) (k:=7) (by decide) hz hu (by decide +kernel) h2 w ex ey (by decide +kernel) hx hy

def claim1 : Prop :=
  ¬ ((0:ℤ) % 3 = 0 ∧ ((1:ℤ)*3+(0)*1) % 12 = 0) ∧
  ¬ ((1:ℤ) % 3 = 0 ∧ ((0:ℤ)*3+(1)*1) % 12 = 0) ∧
  ¬ ((0:ℤ) % 3 = 0 ∧ ((2:ℤ)*3+(0)*1) % 12 = 0) ∧
  ¬ ((2:ℤ) % 3 = 0 ∧ ((0:ℤ)*3+(2)*1) % 12 = 0) ∧
  ¬ ((1:ℤ) % 3 = 0 ∧ ((1:ℤ)*3+(1)*1) % 12 = 0) ∧
  ¬ ((-1:ℤ) % 3 = 0 ∧ ((1:ℤ)*3+(-1)*1) % 12 = 0)

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  ((0:ℤ) % 3 = 0 ∧ ((4:ℤ)*3+(0)*1) % 12 = 0) ∧
  |(4:ℤ)| + |(0:ℤ)| = 4

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  0 < (1/40000:ℚ) ∧
  12*(1/40000:ℚ)^2/8=(3/3200000000:ℚ) ∧
  (3/3200000000:ℚ)+(79997/3200000000:ℚ)=(1/40000:ℚ) ∧
  (79997/3200000000:ℚ) > 0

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
