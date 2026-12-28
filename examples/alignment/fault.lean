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
    AlignmentLaw.Near Xa (⟨(8 : ℝ), (-18 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Xb (⟨(-9 : ℝ), (12 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Xc (⟨(24 : ℝ), (8 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Ya (⟨(16 : ℝ), (-16 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Yb (⟨(12 : ℝ), (-16 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Yc (⟨(51 : ℝ), (17 : ℝ)⟩ : ℂ) (0 : ℝ) →
    (((conj Xb) * (((((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) + ((Xb * Xc) * Ya)) * ((((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) + ((Xb * Xc) * Ya)))) - ((Xb * ((conj Xc) * (conj Xc))) * (((Xc * Yb) - (Xb * Yc)) * ((Xc * Yb) - (Xb * Yc))))) ≠ 0

private theorem check1 : claim1 := by
  unfold claim1
  intro Xa Xb Xc Ya Yb Yc hXa hXb hXc hYa hYb hYc
  have r0 : AlignmentLaw.Near (conj Xb) (⟨(-9 : ℝ), (-12 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.reflect hXb (by apply Complex.ext <;> norm_num)
  have r1 : AlignmentLaw.Near (Xa * Xc) (⟨(336 : ℝ), (-368 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply hXa hXc (AlignmentLaw.ceiling (u := (4924428900898052361/250000000000000000 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (790569415042094833/31250000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r2 : AlignmentLaw.Near ((Xa * Xc) * Yb) (⟨(-1856 : ℝ), (-9792 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r1 hYb (AlignmentLaw.ceiling (u := (124579292019179495737/250000000000000000 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (20 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r3 : AlignmentLaw.Near ((2:ℂ) * Xa) (⟨(16 : ℝ), (-36 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply (AlignmentLaw.point (2:ℂ)) hXa (AlignmentLaw.ceiling (u := (2 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (4924428900898052361/250000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r4 : AlignmentLaw.Near (((2:ℂ) * Xa) * Xb) (⟨(288 : ℝ), (516 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r3 hXb (AlignmentLaw.ceiling (u := (39395431207184418887/1000000000000000000 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (15 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r5 : AlignmentLaw.Near ((((2:ℂ) * Xa) * Xb) * Yc) (⟨(5916 : ℝ), (31212 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r4 hYc (AlignmentLaw.ceiling (u := (118186293621553256661/200000000000000000 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (13439680055715612161/250000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r6 : AlignmentLaw.Near (((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) (⟨(-7772 : ℝ), (-41004 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.subtract r2 r5 (by apply Complex.ext <;> norm_num) (by norm_num)
  have r7 : AlignmentLaw.Near (Xb * Xc) (⟨(-312 : ℝ), (216 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply hXb hXc (AlignmentLaw.ceiling (u := (15 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (790569415042094833/31250000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r8 : AlignmentLaw.Near ((Xb * Xc) * Ya) (⟨(-1536 : ℝ), (8448 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r7 hYa (AlignmentLaw.ceiling (u := (2371708245126284499/6250000000000000 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (22627416997969520781/1000000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r9 : AlignmentLaw.Near ((((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) + ((Xb * Xc) * Ya)) (⟨(-9308 : ℝ), (-32556 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.merge r6 r8 (by apply Complex.ext <;> norm_num) (by norm_num)
  have r10 : AlignmentLaw.Near (((((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) + ((Xb * Xc) * Ya)) * ((((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) + ((Xb * Xc) * Ya))) (⟨(-973254272 : ℝ), (606062496 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r9 r9 (AlignmentLaw.ceiling (u := (4232559804657224214329/125000000000000000 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (4232559804657224214329/125000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r11 : AlignmentLaw.Near ((conj Xb) * (((((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) + ((Xb * Xc) * Ya)) * ((((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) + ((Xb * Xc) * Ya)))) (⟨(16032038400 : ℝ), (6224488800 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r0 r10 (AlignmentLaw.ceiling (u := (15 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (1146532000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r12 : AlignmentLaw.Near (conj Xc) (⟨(24 : ℝ), (-8 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.reflect hXc (by apply Complex.ext <;> norm_num)
  have r13 : AlignmentLaw.Near ((conj Xc) * (conj Xc)) (⟨(512 : ℝ), (-384 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r12 r12 (AlignmentLaw.ceiling (u := (790569415042094833/31250000000000000 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (790569415042094833/31250000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r14 : AlignmentLaw.Near (Xb * ((conj Xc) * (conj Xc))) (⟨(0 : ℝ), (9600 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply hXb r13 (AlignmentLaw.ceiling (u := (15 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (640 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r15 : AlignmentLaw.Near (Xc * Yb) (⟨(416 : ℝ), (-288 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply hXc hYb (AlignmentLaw.ceiling (u := (790569415042094833/31250000000000000 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (20 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r16 : AlignmentLaw.Near (Xb * Yc) (⟨(-663 : ℝ), (459 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply hXb hYc (AlignmentLaw.ceiling (u := (15 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (13439680055715612161/250000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r17 : AlignmentLaw.Near ((Xc * Yb) - (Xb * Yc)) (⟨(1079 : ℝ), (-747 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.subtract r15 r16 (by apply Complex.ext <;> norm_num) (by norm_num)
  have r18 : AlignmentLaw.Near (((Xc * Yb) - (Xb * Yc)) * ((Xc * Yb) - (Xb * Yc))) (⟨(606232 : ℝ), (-1612026 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r17 r17 (AlignmentLaw.ceiling (u := (65617261448493871139/50000000000000000 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (65617261448493871139/50000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r19 : AlignmentLaw.Near ((Xb * ((conj Xc) * (conj Xc))) * (((Xc * Yb) - (Xb * Yc)) * ((Xc * Yb) - (Xb * Yc)))) (⟨(15475449600 : ℝ), (5819827200 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r14 r18 (AlignmentLaw.ceiling (u := (9600 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (1722250 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r20 : AlignmentLaw.Near (((conj Xb) * (((((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) + ((Xb * Xc) * Ya)) * ((((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) + ((Xb * Xc) * Ya)))) - ((Xb * ((conj Xc) * (conj Xc))) * (((Xc * Yb) - (Xb * Yc)) * ((Xc * Yb) - (Xb * Yc))))) (⟨(556588800 : ℝ), (404661600 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.subtract r11 r19 (by apply Complex.ext <;> norm_num) (by norm_num)
  exact AlignmentLaw.away r20 (by norm_num)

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
