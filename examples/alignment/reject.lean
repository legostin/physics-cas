-- Exact polynomial and complex error bounds. Readout extraction, geometry compilation,
-- the rank search and the continuous coefficient enclosures remain external.
import PhysicsCAS.Alignment
open scoped ComplexConjugate

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ p0 p1 p2 p3 p4 p5 : ℂ, (2:ℂ)*((1:ℂ)*p0^2*p2^1)*((-1:ℂ)*p1^2*p2^1)*((2:ℂ)*p0^1*p1^1*p3^1*p5^1) + (-1:ℂ)*((1:ℂ)*p0^2*p2^1)*((2:ℂ)*p0^1*p1^1*p3^1)*((-1:ℂ)*p1^2*p2^1*p5^1 + (1:ℂ)*p1^2*p4^1) + (-1:ℂ)*((-1:ℂ)*p1^2*p2^1)*((2:ℂ)*p0^1*p1^1*p3^1)*((1:ℂ)*p0^2*p2^1*p5^1 + (1:ℂ)*p0^2*p4^1) = 0

private theorem check0 : claim0 := by
  unfold claim0
  intro p0 p1 p2 p3 p4 p5
  ring

def claim1 : Prop :=
  ∀ Xa Xb Xc Ya Yb Yc : ℂ,
    AlignmentLaw.Near Xa (⟨(0 : ℝ), (6 : ℝ)⟩ : ℂ) (1/10 : ℝ) →
    AlignmentLaw.Near Xb (⟨(-9 : ℝ), (12 : ℝ)⟩ : ℂ) (1/10 : ℝ) →
    AlignmentLaw.Near Xc (⟨(24 : ℝ), (8 : ℝ)⟩ : ℂ) (1/10 : ℝ) →
    AlignmentLaw.Near Ya (⟨(0 : ℝ), (32 : ℝ)⟩ : ℂ) (1/10 : ℝ) →
    AlignmentLaw.Near Yb (⟨(12 : ℝ), (-16 : ℝ)⟩ : ℂ) (1/10 : ℝ) →
    AlignmentLaw.Near Yc (⟨(51 : ℝ), (17 : ℝ)⟩ : ℂ) (1/10 : ℝ) →
    ((((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) + ((Xb * Xc) * Ya)) ≠ 0

private theorem check1 : claim1 := by
  unfold claim1
  intro Xa Xb Xc Ya Yb Yc hXa hXb hXc hYa hYb hYc
  have r0 : AlignmentLaw.Near (Xa * Xc) (⟨(-48 : ℝ), (144 : ℝ)⟩ : ℂ) (981194415042094833/312500000000000000 : ℝ) :=
    AlignmentLaw.multiply hXa hXc (AlignmentLaw.ceiling (u := (6 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (790569415042094833/31250000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r1 : AlignmentLaw.Near ((Xa * Xc) * Yb) (⟨(1728 : ℝ), (2496 : ℝ)⟩ : ℂ) (244654242325986751413/3125000000000000000 : ℝ) :=
    AlignmentLaw.multiply r0 hYb (AlignmentLaw.ceiling (u := (2371708245126284499/15625000000000000 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (20 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r2 : AlignmentLaw.Near ((2:ℂ) * Xa) (⟨(0 : ℝ), (12 : ℝ)⟩ : ℂ) (1/5 : ℝ) :=
    AlignmentLaw.multiply (AlignmentLaw.point (2:ℂ)) hXa (AlignmentLaw.ceiling (u := (2 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (6 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r3 : AlignmentLaw.Near (((2:ℂ) * Xa) * Xb) (⟨(-144 : ℝ), (-108 : ℝ)⟩ : ℂ) (211/50 : ℝ) :=
    AlignmentLaw.multiply r2 hXb (AlignmentLaw.ceiling (u := (12 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (15 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r4 : AlignmentLaw.Near ((((2:ℂ) * Xa) * Xb) * Yc) (⟨(-5508 : ℝ), (-7956 : ℝ)⟩ : ℂ) (3066047491755994165971/12500000000000000000 : ℝ) :=
    AlignmentLaw.multiply r3 hYc (AlignmentLaw.ceiling (u := (180 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (13439680055715612161/250000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r5 : AlignmentLaw.Near (((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) (⟨(7236 : ℝ), (10452 : ℝ)⟩ : ℂ) (4044664461059941171623/12500000000000000000 : ℝ) :=
    AlignmentLaw.subtract r1 r4 (by apply Complex.ext <;> norm_num) (by norm_num)
  have r6 : AlignmentLaw.Near (Xb * Xc) (⟨(-312 : ℝ), (216 : ℝ)⟩ : ℂ) (1262444415042094833/312500000000000000 : ℝ) :=
    AlignmentLaw.multiply hXb hXc (AlignmentLaw.ceiling (u := (15 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (790569415042094833/31250000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r7 : AlignmentLaw.Near ((Xb * Xc) * Ya) (⟨(-6912 : ℝ), (-9984 : ℝ)⟩ : ℂ) (523830069484826666343/3125000000000000000 : ℝ) :=
    AlignmentLaw.multiply r6 hYa (AlignmentLaw.ceiling (u := (2371708245126284499/6250000000000000 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (32 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r8 : AlignmentLaw.Near ((((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) + ((Xb * Xc) * Ya)) (⟨(324 : ℝ), (468 : ℝ)⟩ : ℂ) (1227996947799849567399/2500000000000000000 : ℝ) :=
    AlignmentLaw.merge r5 r7 (by apply Complex.ext <;> norm_num) (by norm_num)
  exact AlignmentLaw.away r8 (by norm_num)

theorem constraints : (claim0 ∧ claim1) :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms AlignmentLaw.aligned
#print axioms AlignmentLaw.diagnose
#print axioms AlignmentLaw.commutator
#print axioms AlignmentLaw.rotate
#print axioms AlignmentLaw.orthogonal
#print axioms AlignmentLaw.geometry
#print axioms AlignmentLaw.spectator
#print axioms AlignmentLaw.collision
#print axioms AlignmentLaw.phase
#print axioms AlignmentLaw.resonance
#print axioms AlignmentLaw.transfer
#print axioms AlignmentLaw.point
#print axioms AlignmentLaw.merge
#print axioms AlignmentLaw.subtract
#print axioms AlignmentLaw.reflect
#print axioms AlignmentLaw.ceiling
#print axioms AlignmentLaw.multiply
#print axioms AlignmentLaw.away
#print axioms AlignmentLaw.sensitive
#print axioms AlignmentLaw.mixing
#print axioms AlignmentLaw.gap
#print axioms AlignmentLaw.correlation
#print axioms AlignmentLaw.neighbours
#print axioms AlignmentLaw.lattice
#print axioms AlignmentLaw.two
#print axioms AlignmentLaw.forecast
#print axioms AlignmentLaw.phaseLock
#print axioms AlignmentLaw.negative
#print axioms AlignmentLaw.direction
#print axioms AlignmentLaw.nonreal
#print axioms AlignmentLaw.wrongSign
#print axioms AlignmentLaw.sectionFive
#print axioms AlignmentLaw.sectionSix
