-- Visible Hessians and orthogonality bounds. Integer harmonic tests for
-- uniform schemes. Perturbations and the matter model are external.
import PhysicsCAS.Shield

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (0 : ℤ)*(1)+(1)*(0) = 0

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  (0 : ℤ)*(0)+(1)*(1) = 1

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  (1 : ℤ)*(1)+(0)*(0) = 1

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  (1 : ℤ)*(0)+(0)*(1) = 0

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  (1 : ℤ)*(1)+(-1)*(0) = 1

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  (1 : ℤ)*(0)+(-1)*(1) = -1

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  ∀ s t : ℝ, (0 : ℝ) * ((0)*s+(1)*t)^2 + (1 : ℝ) * ((1)*s+(0)*t)^2 + (0 : ℝ) * ((1)*s+(-1)*t)^2 = (1 : ℝ)*s^2+2*(0 : ℝ)*s*t+(0 : ℝ)*t^2

private theorem check6 : claim6 := by
  unfold claim6
  intro s t
  ring

def claim7 : Prop :=
  ∀ s t : ℝ, (1 : ℝ) * ((0)*s+(1)*t)^2 + (1 : ℝ) * ((1)*s+(0)*t)^2 + (-1 : ℝ) * ((1)*s+(-1)*t)^2 = (0 : ℝ)*s^2+2*(1 : ℝ)*s*t+(0 : ℝ)*t^2

private theorem check7 : claim7 := by
  unfold claim7
  intro s t
  ring

def claim8 : Prop :=
  ∀ s t : ℝ, (1 : ℝ) * ((0)*s+(1)*t)^2 + (1 : ℝ) * ((1)*s+(0)*t)^2 + (0 : ℝ) * ((1)*s+(-1)*t)^2 = (1 : ℝ)*s^2+2*(0 : ℝ)*s*t+(1 : ℝ)*t^2

private theorem check8 : claim8 := by
  unfold claim8
  intro s t
  ring

open ShieldLaw
set_option maxRecDepth 12000
def modes : List Mode := [(0, 1), (1, 0), (1, -1)]
def columns : List Mode := [(0, 0), (0, 1), (0, -1), (1, 0), (-1, 0), (1, -1), (-1, 1), (0, 2), (1, 1), (-1, 2), (2, 0), (2, -1)]

def claim9 : Prop :=
  columns.Nodup

private theorem check9 : claim9 := by
  unfold claim9
  decide +kernel

def claim10 : Prop :=
  differences modes 3 columns = true

private theorem check10 : claim10 := by
  unfold claim10
  exact Packed.pairs (l := columns) (w := 9) (o := 10) (r := 1) (d := 3) (h := modes) (by unfold Packed.safe; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def claim11 : Prop :=
  ∀ (n : ℕ) (f g : Mode → Fin n → ℂ) (c : ℂ), c ≠ 0 →
  (∀ p, ∑ t, g p t * f p t = c) →
  (∀ p q : Mode, p ≠ q → (p.1-q.1,p.2-q.2) ∈ reach modes 3 → ∑ t, g p t * f q t = 0) →
  12 ≤ n

private theorem check11 : claim11 := by
  unfold claim11
  intro n f g c nz diag other
  exact ShieldLaw.minimum (h := modes) (l := columns) (d := 3) check10 check9 f g c nz diag other

def support : List Mode := [(0, 0), (0, 1), (0, -1), (1, 0), (-1, 0), (1, -1), (-1, 1), (0, 2), (1, 1), (-1, 2), (0, -2), (-1, -1), (1, -2), (2, 0), (2, -1), (-2, 0), (-2, 1), (2, -2), (-2, 2), (0, 3), (1, 2), (-1, 3), (2, 1), (-2, 3), (0, -3), (-1, -2), (1, -3), (-2, -1), (2, -3), (3, 0), (3, -1), (3, -2), (-3, 0), (-3, 1), (-3, 2), (3, -3), (-3, 3)]

def claim12 : Prop :=
  covers modes 3 6 2 4 = true

private theorem check12 : claim12 := by
  unfold claim12
  exact Packed.certify (l := support) (a := 6) (b := 2) (k := 4) (w := 9) (o := 10) (r := 1) (d := 3) (h := modes) (by unfold Packed.safe; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def claim13 : Prop :=
  (6 : ℕ)*2 = 12

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  (2,2) ∈ reach modes 4 ∧ removes 6 2 4 (2,2) = false

private theorem check14 : claim14 := by
  unfold claim14
  exact ⟨Packed.decode (p := (2,2)) (w := 9) (o := 10) (r := 1) (d := 4) (h := modes) (by unfold Packed.safe; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

def claim15 : Prop :=
  ∀ s t : ℝ, (-1/16 : ℝ)*((-2)*s+(-2)*t)^2 + (-1/16 : ℝ)*((2)*s+(2)*t)^2 = (-1/2 : ℝ)*s^2+2*(-1/2 : ℝ)*s*t+(-1/2 : ℝ)*t^2

private theorem check15 : claim15 := by
  unfold claim15
  intro s t
  ring

def claim16 : Prop :=
  ∀ s t : ℝ, (-1/16 : ℝ)*((-2)*s+(4)*t)^2 + (-1/16 : ℝ)*((2)*s+(-4)*t)^2 = (-1/2 : ℝ)*s^2+2*(1 : ℝ)*s*t+(-2 : ℝ)*t^2

private theorem check16 : claim16 := by
  unfold claim16
  intro s t
  ring

def claim17 : Prop :=
  ∀ s t : ℝ, (-1/16 : ℝ)*((-4)*s+(2)*t)^2 + (-1/16 : ℝ)*((4)*s+(-2)*t)^2 = (-2 : ℝ)*s^2+2*(1 : ℝ)*s*t+(-1/2 : ℝ)*t^2

private theorem check17 : claim17 := by
  unfold claim17
  intro s t
  ring

theorem constraints : ((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ (claim7 ∧ claim8)))) ∧ (((claim9 ∧ claim10) ∧ (claim11 ∧ claim12)) ∧ ((claim13 ∧ claim14) ∧ (claim15 ∧ (claim16 ∧ claim17))))) :=
  ⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, ⟨check7, check8⟩⟩⟩⟩, ⟨⟨⟨check9, check10⟩, ⟨check11, check12⟩⟩, ⟨⟨check13, check14⟩, ⟨check15, ⟨check16, check17⟩⟩⟩⟩⟩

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
