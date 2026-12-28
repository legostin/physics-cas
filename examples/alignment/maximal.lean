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
    AlignmentLaw.Near Xa (⟨(0 : ℝ), (-27/25 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Xb (⟨(81/50 : ℝ), (-54/25 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Xc (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Ya (⟨(0 : ℝ), (2820399630365536993615433160336758038752422568948773109810687047687697541295910825821567747552313917272528695731896015/19933590745198131594080262000330618509695463358796686681205176467097085690148069003365955644910965320233476923071503311 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Yb (⟨(44774297437799580552944119118003732160089440587641481365926176945355786201688965198406640821321912796496120188389119911/146179665464786298356588588002424535737766731297842368995504627425378628394419172691350341396013745681712164102524357614 : ℝ), (-29849531625199720368629412745335821440059627058427654243950784630237190801125976798937760547547941864330746792259413274/73089832732393149178294294001212267868883365648921184497752313712689314197209586345675170698006872840856082051262178807 : ℝ)⟩ : ℂ) (0 : ℝ) →
    AlignmentLaw.Near Yc (⟨(854190217255835544155116324822171445291473741529964589655360947759702075463124355230984463946904569600/105508291000406989206825625250899710247995296433655088525312495924840660617357124745815332791883346564367037 : ℝ), (854190217255835544155116324822171445291473741529964589655360947759702075463124355230984463946904569600/316524873001220967620476875752699130743985889300965265575937487774521981852071374237445998375650039693101111 : ℝ)⟩ : ℂ) (0 : ℝ) →
    ((((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) + ((Xb * Xc) * Ya)) ≠ 0

private theorem check1 : claim1 := by
  unfold claim1
  intro Xa Xb Xc Ya Yb Yc hXa hXb hXc hYa hYb hYc
  have r0 : AlignmentLaw.Near (Xa * Xc) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply hXa hXc (AlignmentLaw.ceiling (u := (27/25 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (0 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r1 : AlignmentLaw.Near ((Xa * Xc) * Yb) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r0 hYb (AlignmentLaw.ceiling (u := (0 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (25524695526470363/50000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r2 : AlignmentLaw.Near ((2:ℂ) * Xa) (⟨(0 : ℝ), (-54/25 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply (AlignmentLaw.point (2:ℂ)) hXa (AlignmentLaw.ceiling (u := (2 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (27/25 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r3 : AlignmentLaw.Near (((2:ℂ) * Xa) * Xb) (⟨(-2916/625 : ℝ), (-2187/625 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r2 hXb (AlignmentLaw.ceiling (u := (54/25 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (27/10 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r4 : AlignmentLaw.Near ((((2:ℂ) * Xa) * Xb) * Yc) (⟨(-74724560205540493402689576095443558034098122909041302303050975710018737561514118595606520906075211748608/2637707275010174730170640631272492756199882410841377213132812398121016515433928118645383319797083664109175925 : ℝ), (-8302728911726721489187730677271506448233124767671255811450108412224304173501568732845168989563912416512/202900559616167286936203125482499442784606339295490554856370184470847424264148316818875639984391051085321225 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r3 hYc (AlignmentLaw.ceiling (u := (729/125 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (1066735536433/125000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r5 : AlignmentLaw.Near (((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) (⟨(74724560205540493402689576095443558034098122909041302303050975710018737561514118595606520906075211748608/2637707275010174730170640631272492756199882410841377213132812398121016515433928118645383319797083664109175925 : ℝ), (8302728911726721489187730677271506448233124767671255811450108412224304173501568732845168989563912416512/202900559616167286936203125482499442784606339295490554856370184470847424264148316818875639984391051085321225 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.subtract r1 r4 (by apply Complex.ext <;> norm_num) (by norm_num)
  have r6 : AlignmentLaw.Near (Xb * Xc) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply hXb hXc (AlignmentLaw.ceiling (u := (27/10 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (0 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r7 : AlignmentLaw.Near ((Xb * Xc) * Ya) (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) (0 : ℝ) :=
    AlignmentLaw.multiply r6 hYa (AlignmentLaw.ceiling (u := (0 : ℝ)) (by norm_num) (by norm_num)) (AlignmentLaw.ceiling (u := (70744896552191741/500000000000000000 : ℝ)) (by norm_num) (by norm_num)) (by apply Complex.ext <;> norm_num) (by norm_num)
  have r8 : AlignmentLaw.Near ((((Xa * Xc) * Yb) - ((((2:ℂ) * Xa) * Xb) * Yc)) + ((Xb * Xc) * Ya)) (⟨(74724560205540493402689576095443558034098122909041302303050975710018737561514118595606520906075211748608/2637707275010174730170640631272492756199882410841377213132812398121016515433928118645383319797083664109175925 : ℝ), (8302728911726721489187730677271506448233124767671255811450108412224304173501568732845168989563912416512/202900559616167286936203125482499442784606339295490554856370184470847424264148316818875639984391051085321225 : ℝ)⟩ : ℂ) (0 : ℝ) :=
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
