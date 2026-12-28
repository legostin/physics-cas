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
    AlignmentLaw.Near Xa (⟨(0 : ℝ), (-48/25 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Xb (⟨(72/25 : ℝ), (-96/25 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Xc (⟨(42/25 : ℝ), (14/25 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Ya (⟨(0 : ℝ), (5203643300583915281406848917395833733836315508503683371894048696543503369809352571045562478278335231876080070780048981068/17760829353971535250325513442294581092138657852687847832953812232183503349921929481999066479615670100328027938456709450101 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Yb (⟨(2178711901356574040058297390648219131668368127880665448357359676226791962246799220422094769085936614494215029970566732706/538206950120349553040167074008926699761777510687510540392539764611621313633997863090880802412596063646303876922930589397 : ℝ), (-8714847605426296160233189562592876526673472511522661793429438704907167848987196881688379076343746457976860119882266930824/1614620850361048659120501222026780099285332532062531621177619293834863940901993589272642407237788190938911630768791768191 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Yc (⟨(127166721813275933332963374038288652270439831264496894321332929108469999403631637732858697742893661568442412465989342674/120821968394364185376364037022412116273052094235971753965672192055670090815795438653054874010990953063455972370453805783 : ℝ), (127166721813275933332963374038288652270439831264496894321332929108469999403631637732858697742893661568442412465989342674/362465905183092556129092111067236348819156282707915261897016576167010272447386315959164622032972859190367917111361417349 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near ((((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) + ((Xb * Xc) * Ya)) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro Xa Xb Xc Ya Yb Yc hXa hXb hXc hYa hYb hYc
  have r0 : AlignmentLaw.Near (Xa * Xc) (⟨(672/625 : ℝ), (-2016/625 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply hXa hXc (AlignmentLaw.ceiling (u := (48/25 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (885437744847146213/500000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r1 : AlignmentLaw.Near ((Xa * Xc) * Yb) (⟨(-69718780843410369281865516500743012213387780092181294347435509639257342791897575053507032610749971663814880959058135446592/5339354663892356676985784464374272815096999113963398218179957982258147952718232768758738119172579996491109890108438386875 : ℝ), (-69718780843410369281865516500743012213387780092181294347435509639257342791897575053507032610749971663814880959058135446592/3696476305771631545605543090720650410451768617359275689509201680024871659574161147602203313273324612955383770075072729375 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r0 hYb (AlignmentLaw.ceiling (u := (1700040470106520729/500000000000000000 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (6746822019762063123/1000000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r2 : AlignmentLaw.Near ((2:ℂ) * Xa) (⟨(0 : ℝ), (-96/25 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply (AlignmentLaw.point (2:ℂ)) hXa (AlignmentLaw.ceiling (u := (2 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (48/25 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r3 : AlignmentLaw.Near (((2:ℂ) * Xa) * Xb) (⟨(-9216/625 : ℝ), (-6912/625 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r2 hXb (AlignmentLaw.ceiling (u := (96/25 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (24/5 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r4 : AlignmentLaw.Near ((((2:ℂ) * Xa) * Xb) * Yc) (⟨(-32554680784198638933238623753801894981232596803711204946261229851768319847329699259611826622180777361521257591293271724544/2796804823943615402230649005148428617431761440647494304760930371659029879995264783635529490995160950542962323390134393125 : ℝ), (-32554680784198638933238623753801894981232596803711204946261229851768319847329699259611826622180777361521257591293271724544/1936249493499426047698141618948912119760450228140572980219105641917789916919798696363058878381265273452820070039323810625 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r3 hYc (AlignmentLaw.ceiling (u := (2304/125 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (554723186038474503/500000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r5 : AlignmentLaw.Near (((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) (⟨(-83258292809342644502509582678333339741381048136058933950304779144696053916949641136728999652453363710017281132480783697088/58732901302815923446843629108117000966066990253597380399979537804839627479900560456346119310898379961402208791192822255625 : ℝ), (-83258292809342644502509582678333339741381048136058933950304779144696053916949641136728999652453363710017281132480783697088/40661239363487947001660973997927154514969454790952032584601218480273588255315772623624236446006570742509221470825800023125 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.subtract r1 r4 (by apply Complex.ext <;> norm_num) (by norm_num)
  have r6 : AlignmentLaw.Near (Xb * Xc) (⟨(4368/625 : ℝ), (-3024/625 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply hXb hXc (AlignmentLaw.ceiling (u := (24/5 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (885437744847146213/500000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r7 : AlignmentLaw.Near ((Xb * Xc) * Ya) (⟨(83258292809342644502509582678333339741381048136058933950304779144696053916949641136728999652453363710017281132480783697088/58732901302815923446843629108117000966066990253597380399979537804839627479900560456346119310898379961402208791192822255625 : ℝ), (83258292809342644502509582678333339741381048136058933950304779144696053916949641136728999652453363710017281132480783697088/40661239363487947001660973997927154514969454790952032584601218480273588255315772623624236446006570742509221470825800023125 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r6 hYa (AlignmentLaw.ceiling (u := (1700040470106520729/200000000000000000 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (146492125927112689/500000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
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
