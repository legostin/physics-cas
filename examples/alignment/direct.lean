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
    AlignmentLaw.Near Xa (⟨(0 : ℝ), (-648/625 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Xb (⟨(972/625 : ℝ), (-1296/625 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Xc (⟨(567/625 : ℝ), (189/625 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Ya (⟨(0 : ℝ), (260844490785467755811920853052500071129054924867785205621819014981116854554428635773075654004797345932994817869659058666/1827245818309828729457357350030306696722084141223029612443807842817232854930239658641879267450171821021402051281554470175 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Yb (⟨(556243903051179227051877700632090399134143847534122994585587193086530508038294484843143967682685507553474724939426472951/1827245818309828729457357350030306696722084141223029612443807842817232854930239658641879267450171821021402051281554470175 : ℝ), (-741658537401572302735836934176120532178858463378830659447449590782040677384392646457525290243580676737966299919235297268/1827245818309828729457357350030306696722084141223029612443807842817232854930239658641879267450171821021402051281554470175 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.defect Xa Xb Xc Ya Yb Yc = 0 →
    AlignmentLaw.Near Yc (⟨(254013885672553205045887738651022885241678364720905599922615673310052146687/9645923095600278536197597250306329824129857868630260552433448395988286257975 : ℝ), (254013885672553205045887738651022885241678364720905599922615673310052146687/28937769286800835608592791750918989472389573605890781657300345187964858773925 : ℝ)⟩ : ℂ) (0 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro Xa Xb Xc Ya Yb Yc hXa hXb hXc hYa hYb
  have r0 : AlignmentLaw.Near ((2:ℂ) * Xa) (⟨(0 : ℝ), (-1296/625 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply (AlignmentLaw.point (2:ℂ)) hXa (AlignmentLaw.ceiling (u := (2 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (648/625 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r1 : AlignmentLaw.Near (((2:ℂ) * Xa) * Xb) (⟨(-1679616/390625 : ℝ), (-1259712/390625 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r0 hXb (AlignmentLaw.ceiling (u := (1296/625 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (324/125 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r2 : AlignmentLaw.Near ((1:ℂ) * Xa) (⟨(0 : ℝ), (-648/625 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply (AlignmentLaw.point (1:ℂ)) hXa (AlignmentLaw.ceiling (u := (1 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (648/625 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r3 : AlignmentLaw.Near (((1:ℂ) * Xa) * Xc) (⟨(122472/390625 : ℝ), (-367416/390625 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r2 hXc (AlignmentLaw.ceiling (u := (648/625 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (95627276443491791/100000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r4 : AlignmentLaw.Near ((((1:ℂ) * Xa) * Xc) * Yb) (⟨(-29196129983350295269498956750777160869752942269371047739808300590725813305914000920446940575728796920466781362620616712252088/101966842539610978206325744979369793343866302523606563194408919800068797708160695236712012692531909655212168040265316416015625 : ℝ), (-3244014442594477252166550750086351207750326918819005304423144510080645922879333435605215619525421880051864595846735190250232/7843603272277767554332749613797676411066638655662043322646839984620676746781591941285539437887069973477859080020408955078125 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r3 hYb (AlignmentLaw.ceiling (u := (99146360216612289/100000000000000000 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (126840237156691413/250000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r5 : AlignmentLaw.Near ((1:ℂ) * Xb) (⟨(972/625 : ℝ), (-1296/625 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply (AlignmentLaw.point (1:ℂ)) hXb (AlignmentLaw.ceiling (u := (1 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (324/125 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r6 : AlignmentLaw.Near (((1:ℂ) * Xb) * Xc) (⟨(796068/390625 : ℝ), (-551124/390625 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r5 hXc (AlignmentLaw.ceiling (u := (324/125 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (95627276443491791/100000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r7 : AlignmentLaw.Near ((((1:ℂ) * Xb) * Xc) * Ya) (⟨(20536808448521447350584152602529435600132752344690464809017054687493292192779275351685792391105704639996548000513997006891512/101966842539610978206325744979369793343866302523606563194408919800068797708160695236712012692531909655212168040265316416015625 : ℝ), (2281867605391271927842683622503270622236972482743384978779672743054810243642141705742865821233967182221838666723777445210168/7843603272277767554332749613797676411066638655662043322646839984620676746781591941285539437887069973477859080020408955078125 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r6 hYa (AlignmentLaw.ceiling (u := (2478659005415307223/1000000000000000000 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (142752818570817401/1000000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r8 : AlignmentLaw.Near (((((1:ℂ) * Xa) * Xc) * Yb) + ((((1:ℂ) * Xb) * Xc) * Ya)) (⟨(-319984339948343343034765335031557340813565136179301435089718035056752409807374144/3767938709218858803202186425900910087550725729933695528294315779682924319521484375 : ℝ), (-462199602147607051050216595045582825619594085592324295129592717304197925277318208/3767938709218858803202186425900910087550725729933695528294315779682924319521484375 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.merge r4 r7 (by apply Complex.ext <;> norm_num) (by norm_num)
  intro law
  unfold AlignmentLaw.defect at law
  have e : (((2:ℂ) * Xa) * Xb)*Yc = (((((1:ℂ) * Xa) * Xc) * Yb) + ((((1:ℂ) * Xb) * Xc) * Ya)) := by linear_combination -law
  exact AlignmentLaw.forecast (m := (419904/78125 : ℝ)) r1 r8 e (by apply Complex.ext <;> norm_num) (by norm_num)
    (by norm_num) (AlignmentLaw.ceiling (u := (13879135396957943/500000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by norm_num)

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
