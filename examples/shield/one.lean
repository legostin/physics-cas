-- Visible Hessians and orthogonality bounds. Integer harmonic tests for
-- uniform schemes. Perturbations and the matter model are external.
import PhysicsCAS.Shield

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (1 : ℤ)*(1)+(0)*(0) = 1

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  (1 : ℤ)*(0)+(0)*(1) = 0

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  ∀ s t : ℝ, (1 : ℝ) * ((1)*s+(0)*t)^2 = (1 : ℝ)*s^2+2*(0 : ℝ)*s*t+(0 : ℝ)*t^2

private theorem check2 : claim2 := by
  unfold claim2
  intro s t
  ring

open ShieldLaw
set_option maxRecDepth 12000
def modes : List Mode := [(1, 0)]
def columns : List Mode := [(0, 0), (1, 0), (-1, 0), (2, 0), (-2, 0)]

def claim3 : Prop :=
  columns.Nodup

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  differences modes 4 columns = true

private theorem check4 : claim4 := by
  unfold claim4
  exact Packed.pairs (l := columns) (w := 1) (o := 1) (r := 0) (d := 4) (h := modes) (by unfold Packed.safe; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def claim5 : Prop :=
  ∀ (n : ℕ) (f g : Mode → Fin n → ℂ) (c : ℂ), c ≠ 0 →
  (∀ p, ∑ t, g p t * f p t = c) →
  (∀ p q : Mode, p ≠ q → (p.1-q.1,p.2-q.2) ∈ reach modes 4 → ∑ t, g p t * f q t = 0) →
  5 ≤ n

private theorem check5 : claim5 := by
  unfold claim5
  intro n f g c nz diag other
  exact ShieldLaw.minimum (h := modes) (l := columns) (d := 4) check4 check3 f g c nz diag other

def support : List Mode := [(0, 0), (1, 0), (-1, 0), (2, 0), (-2, 0), (3, 0), (-3, 0), (4, 0), (-4, 0)]

def claim6 : Prop :=
  covers modes 4 5 1 0 = true

private theorem check6 : claim6 := by
  unfold claim6
  exact Packed.certify (l := support) (a := 5) (b := 1) (k := 0) (w := 1) (o := 1) (r := 0) (d := 4) (h := modes) (by unfold Packed.safe; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def claim7 : Prop :=
  (5 : ℕ)*1 = 5

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (5,0) ∈ reach modes 5 ∧ removes 5 1 0 (5,0) = false

private theorem check8 : claim8 := by
  unfold claim8
  exact ⟨Packed.decode (p := (5,0)) (w := 1) (o := 1) (r := 0) (d := 5) (h := modes) (by unfold Packed.safe; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

def claim9 : Prop :=
  ∀ s t : ℝ, (1/32 : ℝ)*((-5)*s+(0)*t)^2 + (1/32 : ℝ)*((5)*s+(0)*t)^2 = (25/16 : ℝ)*s^2+2*(0 : ℝ)*s*t+(0 : ℝ)*t^2

private theorem check9 : claim9 := by
  unfold claim9
  intro s t
  ring

theorem constraints : (((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) ∧ ((claim5 ∧ claim6) ∧ (claim7 ∧ (claim8 ∧ claim9)))) :=
  ⟨⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩, ⟨⟨check5, check6⟩, ⟨check7, ⟨check8, check9⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms ShieldLaw.axes
#print axioms ShieldLaw.pair
#print axioms ShieldLaw.curvature
#print axioms ShieldLaw.opposite
#print axioms ShieldLaw.squares
#print axioms ShieldLaw.cancel
#print axioms ShieldLaw.dimension
#print axioms ShieldLaw.defect
#print axioms ShieldLaw.average
#print axioms ShieldLaw.extend
#print axioms ShieldLaw.geometric
#print axioms ShieldLaw.phase
#print axioms ShieldLaw.protectedMode
#print axioms ShieldLaw.orthogonalModes
#print axioms ShieldLaw.minimum
#print axioms ShieldLaw.Packed.decode
#print axioms ShieldLaw.Packed.pairs
#print axioms ShieldLaw.Packed.certify
#print axioms ShieldLaw.norm
#print axioms ShieldLaw.diagonalize
#print axioms ShieldLaw.acceleration
#print axioms ShieldLaw.rotation
#print axioms ShieldLaw.fixed
#print axioms ShieldLaw.angleLimit
