-- Visible Hessians and orthogonality bounds. Integer harmonic tests for
-- uniform schemes. Perturbations and the matter model are external.
import PhysicsCAS.Shield

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (1 : ℤ)*(1)+(0)*(1) = 1

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  (1 : ℤ)*(-1)+(0)*(1) = -1

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  (0 : ℤ)*(1)+(1)*(1) = 1

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  (0 : ℤ)*(-1)+(1)*(1) = 1

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  ∀ s t : ℝ, (1/2 : ℝ) * ((1)*s+(-1)*t)^2 + (1/2 : ℝ) * ((1)*s+(1)*t)^2 = (1 : ℝ)*s^2+2*(0 : ℝ)*s*t+(1 : ℝ)*t^2

private theorem check4 : claim4 := by
  unfold claim4
  intro s t
  ring

def claim5 : Prop :=
  ∀ s t : ℝ, (-1/2 : ℝ) * ((1)*s+(-1)*t)^2 + (1/2 : ℝ) * ((1)*s+(1)*t)^2 = (0 : ℝ)*s^2+2*(1 : ℝ)*s*t+(0 : ℝ)*t^2

private theorem check5 : claim5 := by
  unfold claim5
  intro s t
  ring

def claim6 : Prop :=
  ∀ s t : ℝ, (-1/2 : ℝ) * ((1)*s+(-1)*t)^2 + (1/2 : ℝ) * ((1)*s+(1)*t)^2 = (0 : ℝ)*s^2+2*(1 : ℝ)*s*t+(0 : ℝ)*t^2

private theorem check6 : claim6 := by
  unfold claim6
  intro s t
  ring

def claim7 : Prop :=
  ∀ s t : ℝ, (-1/2 : ℝ) * ((1)*s+(-1)*t)^2 + (1/2 : ℝ) * ((1)*s+(1)*t)^2 = (0 : ℝ)*s^2+2*(1 : ℝ)*s*t+(0 : ℝ)*t^2

private theorem check7 : claim7 := by
  unfold claim7
  intro s t
  ring

open ShieldLaw
set_option maxRecDepth 12000
def modes : List Mode := [(1, 0), (0, 1)]
def columns : List Mode := [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (2, 0), (1, 1), (1, -1), (-2, 0), (-1, 1), (-1, -1), (0, 2), (0, -2)]

def claim8 : Prop :=
  columns.Nodup

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

def claim9 : Prop :=
  differences modes 4 columns = true

private theorem check9 : claim9 := by
  unfold claim9
  exact Packed.pairs (l := columns) (w := 11) (o := 12) (r := 1) (d := 4) (h := modes) (by unfold Packed.safe; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def claim10 : Prop :=
  ∀ (n : ℕ) (f g : Mode → Fin n → ℂ) (c : ℂ), c ≠ 0 →
  (∀ p, ∑ t, g p t * f p t = c) →
  (∀ p q : Mode, p ≠ q → (p.1-q.1,p.2-q.2) ∈ reach modes 4 → ∑ t, g p t * f q t = 0) →
  13 ≤ n

private theorem check10 : claim10 := by
  unfold claim10
  intro n f g c nz diag other
  exact ShieldLaw.minimum (h := modes) (l := columns) (d := 4) check9 check8 f g c nz diag other

def support : List Mode := [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (2, 0), (1, 1), (1, -1), (-2, 0), (-1, 1), (-1, -1), (0, 2), (0, -2), (3, 0), (2, 1), (2, -1), (1, 2), (1, -2), (-3, 0), (-2, 1), (-2, -1), (-1, 2), (-1, -2), (0, 3), (0, -3), (4, 0), (3, 1), (3, -1), (2, 2), (2, -2), (1, 3), (1, -3), (-4, 0), (-3, 1), (-3, -1), (-2, 2), (-2, -2), (-1, 3), (-1, -3), (0, 4), (0, -4)]

def claim11 : Prop :=
  covers modes 4 13 1 5 = true

private theorem check11 : claim11 := by
  unfold claim11
  exact Packed.certify (l := support) (a := 13) (b := 1) (k := 5) (w := 11) (o := 12) (r := 1) (d := 4) (h := modes) (by unfold Packed.safe; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def claim12 : Prop :=
  (13 : ℕ)*1 = 13

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (3,2) ∈ reach modes 5 ∧ removes 13 1 5 (3,2) = false

private theorem check13 : claim13 := by
  unfold claim13
  exact ⟨Packed.decode (p := (3,2)) (w := 11) (o := 12) (r := 1) (d := 5) (h := modes) (by unfold Packed.safe; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

def claim14 : Prop :=
  ∀ s t : ℝ, (1/32 : ℝ)*((-5)*s+(1)*t)^2 + (1/32 : ℝ)*((5)*s+(-1)*t)^2 = (25/16 : ℝ)*s^2+2*(-5/16 : ℝ)*s*t+(1/16 : ℝ)*t^2

private theorem check14 : claim14 := by
  unfold claim14
  intro s t
  ring

def claim15 : Prop :=
  ((25/16 : ℝ)-(1/16 : ℝ))^2 = (144/169 : ℝ)*((((25/16 : ℝ)-(1/16 : ℝ))^2)+4*(-5/16 : ℝ)^2)

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  ((25/16 : ℝ)-(1/16 : ℝ))*(-5/8 : ℝ)=2*(-5/16 : ℝ)*(3/2 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  ∀ s t : ℝ, (1/32 : ℝ)*((1)*s+(5)*t)^2 + (1/32 : ℝ)*((-1)*s+(-5)*t)^2 = (1/16 : ℝ)*s^2+2*(5/16 : ℝ)*s*t+(25/16 : ℝ)*t^2

private theorem check17 : claim17 := by
  unfold claim17
  intro s t
  ring

def claim18 : Prop :=
  ((1/16 : ℝ)-(25/16 : ℝ))^2 = (144/169 : ℝ)*((((1/16 : ℝ)-(25/16 : ℝ))^2)+4*(5/16 : ℝ)^2)

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  ((1/16 : ℝ)-(25/16 : ℝ))*(-5/8 : ℝ)=2*(5/16 : ℝ)*(3/2 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  (5277781842005815520173034667968750000000000000000000000000000/329000187783351667330172772559435347720016867125704268083601 : ℝ)*(110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ)=(5387881/418366620 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  1+(144/169 : ℝ)*((2171713587064208425148983/125000000000000000000000 : ℝ)^2-1) ≤ (5277781842005815520173034667968750000000000000000000000000000/329000187783351667330172772559435347720016867125704268083601 : ℝ)^2

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  (34718614400244507690286727/1000000000000000000000000 : ℝ)^2+1 ≤ 2*(34718614400244507690286727/1000000000000000000000000 : ℝ)*(2171713587064208425148983/125000000000000000000000 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

theorem constraints : ((((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) ∧ ((claim5 ∧ (claim6 ∧ claim7)) ∧ (claim8 ∧ (claim9 ∧ claim10)))) ∧ (((claim11 ∧ (claim12 ∧ claim13)) ∧ (claim14 ∧ (claim15 ∧ claim16))) ∧ ((claim17 ∧ (claim18 ∧ claim19)) ∧ (claim20 ∧ (claim21 ∧ claim22))))) :=
  ⟨⟨⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩, ⟨⟨check5, ⟨check6, check7⟩⟩, ⟨check8, ⟨check9, check10⟩⟩⟩⟩, ⟨⟨⟨check11, ⟨check12, check13⟩⟩, ⟨check14, ⟨check15, check16⟩⟩⟩, ⟨⟨check17, ⟨check18, check19⟩⟩, ⟨check20, ⟨check21, check22⟩⟩⟩⟩⟩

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
