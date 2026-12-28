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
    AlignmentLaw.Near Xa (⟨(0 : ℝ), (6 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Xb (⟨(-9 : ℝ), (12 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Xc (⟨(-8 : ℝ), (24 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Ya (⟨(0 : ℝ), (32 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Yb (⟨(12 : ℝ), (-16 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Yc (⟨(-16 : ℝ), (48 : ℝ)⟩ : ℂ) (0 : ℝ) →
    0 < ((Xc * Xc) * (conj (Xa * Xb))).re

private theorem check1 : claim1 := by
  unfold claim1
  intro Xa Xb Xc Ya Yb Yc hXa hXb hXc hYa hYb hYc
  have r0 : AlignmentLaw.Near (Xc * Xc) (⟨(-512 : ℝ), (-384 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply hXc hXc (AlignmentLaw.ceiling (u := (790569415042094833/31250000000000000 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (790569415042094833/31250000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r1 : AlignmentLaw.Near (Xa * Xb) (⟨(-72 : ℝ), (-54 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply hXa hXb (AlignmentLaw.ceiling (u := (6 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (15 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r2 : AlignmentLaw.Near (conj (Xa * Xb)) (⟨(-72 : ℝ), (54 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.reflect r1 (by apply Complex.ext <;> norm_num)
  have r3 : AlignmentLaw.Near ((Xc * Xc) * (conj (Xa * Xb))) (⟨(57600 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r0 r2 (AlignmentLaw.ceiling (u := (640 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (90 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  exact AlignmentLaw.wrongSign r3 (by norm_num)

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
