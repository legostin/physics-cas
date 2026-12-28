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
    AlignmentLaw.Near Xb (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Xc (⟨(-81/25 : ℝ), (-27/25 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Ya (⟨(0 : ℝ), (37898754954023499080165680875235130081473860526301280597334113002371585548303992741583888958130135454415193788188602438/219269498197179447534882882003636803606650096946763553493256941138067942591628759037025512094020618522568246153786536421 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Yb (⟨(462194370948743761006685402517962689084051564875325670445239286189620409849268189522682891295941834537545634795748459/1782678847131540223860836439053957752899594284120028890189080822260714980419746008431101724341631044898928830518589727 : ℝ), (-616259161264991681342247203357283585445402086500434227260319048252827213132357586030243855061255779383394179727664612/1782678847131540223860836439053957752899594284120028890189080822260714980419746008431101724341631044898928830518589727 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Yc (⟨(-982135821698476687369596739592813838129485166371784082714901387199365231959567579597813971303318550464164609667018839/10441404676056164168327756285887466838411909378417312071107473387527044885315655192239310099715267548693726007323168401 : ℝ), (-982135821698476687369596739592813838129485166371784082714901387199365231959567579597813971303318550464164609667018839/31324214028168492504983268857662400515235728135251936213322420162581134655946965576717930299145802646081178021969505203 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near ((((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) + ((Xb * Xc) * Ya)) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro Xa Xb Xc Ya Yb Yc hXa hXb hXc hYa hYb hYc
  have r0 : AlignmentLaw.Near (Xa * Xc) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply hXa hXc (AlignmentLaw.ceiling (u := (0 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (3415259872981849679/1000000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r1 : AlignmentLaw.Near ((Xa * Xc) * Yb) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r0 hYb (AlignmentLaw.ceiling (u := (0 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (216057971636547661/500000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r2 : AlignmentLaw.Near ((2:ℂ) * Xa) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply (AlignmentLaw.point (2:ℂ)) hXa (AlignmentLaw.ceiling (u := (2 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (0 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r3 : AlignmentLaw.Near (((2:ℂ) * Xa) * Xb) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r2 hXb (AlignmentLaw.ceiling (u := (0 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (0 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r4 : AlignmentLaw.Near ((((2:ℂ) * Xa) * Xb) * Yc) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r3 hYc (AlignmentLaw.ceiling (u := (0 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (1982993836918181/20000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r5 : AlignmentLaw.Near (((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.subtract r1 r4 (by apply Complex.ext <;> norm_num) (by norm_num)
  have r6 : AlignmentLaw.Near (Xb * Xc) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply hXb hXc (AlignmentLaw.ceiling (u := (0 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (3415259872981849679/1000000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r7 : AlignmentLaw.Near ((Xb * Xc) * Ya) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r6 hYa (AlignmentLaw.ceiling (u := (0 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (86420490003454129/500000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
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
