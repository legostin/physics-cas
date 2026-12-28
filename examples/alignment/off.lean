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
    AlignmentLaw.Near Xa (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Xb (⟨(-9 : ℝ), (12 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Xc (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Ya (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Yb (⟨(12 : ℝ), (-16 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Yc (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near ((((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) + ((Xb * Xc) * Ya)) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro Xa Xb Xc Ya Yb Yc hXa hXb hXc hYa hYb hYc
  have r0 : AlignmentLaw.Near (Xa * Xc) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply hXa hXc (AlignmentLaw.ceiling (u := (0 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (0 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r1 : AlignmentLaw.Near ((Xa * Xc) * Yb) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r0 hYb (AlignmentLaw.ceiling (u := (0 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (20 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r2 : AlignmentLaw.Near ((2:ℂ) * Xa) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply (AlignmentLaw.point (2:ℂ)) hXa (AlignmentLaw.ceiling (u := (2 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (0 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r3 : AlignmentLaw.Near (((2:ℂ) * Xa) * Xb) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r2 hXb (AlignmentLaw.ceiling (u := (0 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (15 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r4 : AlignmentLaw.Near ((((2:ℂ) * Xa) * Xb) * Yc) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r3 hYc (AlignmentLaw.ceiling (u := (0 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (0 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r5 : AlignmentLaw.Near (((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.subtract r1 r4 (by apply Complex.ext <;> norm_num) (by norm_num)
  have r6 : AlignmentLaw.Near (Xb * Xc) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply hXb hXc (AlignmentLaw.ceiling (u := (15 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (0 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r7 : AlignmentLaw.Near ((Xb * Xc) * Ya) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r6 hYa (AlignmentLaw.ceiling (u := (0 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (0 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r8 : AlignmentLaw.Near ((((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) + ((Xb * Xc) * Ya)) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.merge r5 r7 (by apply Complex.ext <;> norm_num) (by norm_num)
  exact r8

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
