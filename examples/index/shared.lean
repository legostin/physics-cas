-- Direct exclusions and compact transition witnesses. Selection, input conversion, coverage and
-- inference from the original data are external.
import PhysicsCAS.Index

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 g0 g1 x0 y0 x1 y1 x2 y2 : ℝ,
    0 ≤ z0 →
    0 ≤ z1 →
    0 ≤ z2 →
    0 ≤ z3 →
    0 ≤ z4 →
    0 ≤ z5 →
    (18419657/20000000 : ℝ) ≤ g0 →
    g0 ≤ (21890653/20000000 : ℝ) →
    (1356227/1562500 : ℝ) ≤ g1 →
    g1 ≤ (949897/800000 : ℝ) →
    0 < x0 →
    0 < y0 →
    (2712609/71900 : ℝ) * z0 + (306916/17975 : ℝ) * z1 + (271063/38600 : ℝ) * z3 + (100/719 : ℝ) * z4 ≤ x0 →
    x0 ≤ (2712609/71900 : ℝ) * z0 + (306916/17975 : ℝ) * z1 + (56801/7720 : ℝ) * z3 + (100/719 : ℝ) * z4 →
    g0*(28472896/89875 : ℝ) ≤ y0 →
    y0 ≤ g0*(2343961/3595 : ℝ) →
    0 < x1 →
    0 < y1 →
    (408608/1025 : ℝ) * z0 + (400689/2050 : ℝ) * z2 + (8282/10625 : ℝ) * z3 + (50/41 : ℝ) * z5 ≤ x1 →
    x1 ≤ (408608/1025 : ℝ) * z0 + (400689/2050 : ℝ) * z2 + (9143/10625 : ℝ) * z3 + (50/41 : ℝ) * z5 →
    g1*(97682/205 : ℝ) ≤ y1 →
    y1 ≤ g1*(305045/328 : ℝ) →
    0 < x2 →
    0 < y2 →
    (5121169/24700 : ℝ) * z0 + (223093/1900 : ℝ) * z2 + (24947/10625 : ℝ) * z3 + (100/247 : ℝ) * z5 ≤ x2 →
    x2 ≤ (5121169/24700 : ℝ) * z0 + (223093/1900 : ℝ) * z2 + (55081/21250 : ℝ) * z3 + (100/247 : ℝ) * z5 →
    g1*(1036324/1235 : ℝ) ≤ y2 →
    y2 ≤ g1*(109265/76 : ℝ) →
    0 < (1 : ℝ) * z0 →
    0 ≤ (4/5 : ℝ) * z0 + (-1 : ℝ) * z2 →
    IndexLaw.Sector x2 x1 y2 y1 →
    IndexLaw.Sector x2 x0 y2 y0 → False

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 z3 z4 z5 g0 g1 x0 y0 x1 y1 x2 y2 w0 w1 w2 w3 w4 w5 glo0 ghi0 glo1 ghi1 xp0 yp0 lx0 ux0 ly0 uy0 xp1 yp1 lx1 ux1 ly1 uy1 xp2 yp2 lx2 ux2 ly2 uy2 cut0 cut1 law2 law3
  have q2 := IndexLaw.cancelGain (l := (1036324/1235 : ℝ)) (h := (305045/328 : ℝ)) (by norm_num) (by norm_num) ly2 uy1
  have e2 := IndexLaw.ratio xp1 yp1 (by norm_num : 0 < (1036324/1235 : ℝ)/(305045/328 : ℝ)) q2 law2
  norm_num [min_def] at e2
  have cut2 : 0 ≤ (-1663359334895612589993/14192592613983062500 : ℝ) * z0 + (-591898888267069330697/14192592613983062500 : ℝ) * z2 + (5903589015016931360649/3015925930471400781250 : ℝ) * z3 + (-3337785523240548/5677037045593225 : ℝ) * z5 := by linarith only [e2, ux2, lx1]
  have low3 : 1*(351372647387/482421875 : ℝ) ≤ y2 := by linarith only [ly2, glo1]
  have high3 : y0 ≤ 1*(51310836896533/71900000000 : ℝ) := by linarith only [uy0, ghi0]
  have q3 := IndexLaw.cancelGain (l := (351372647387/482421875 : ℝ)) (h := (51310836896533/71900000000 : ℝ)) (by norm_num) (by norm_num) low3 high3
  have e3 := IndexLaw.ratio xp0 yp0 (by norm_num : 0 < (351372647387/482421875 : ℝ)/(51310836896533/71900000000 : ℝ)) q3 law3
  norm_num [min_def] at e3
  have cut3 : 0 ≤ (1069854365345019548537/6336888356721825500 : ℝ) * z0 + (-27607523186029693952/1584222089180456375 : ℝ) * z1 + (223093/1900 : ℝ) * z2 + (-18292599043533359275929/3998332826616213358750 : ℝ) * z3 + (-1799027954621440/12673776713443651 : ℝ) * z4 + (100/247 : ℝ) * z5 := by linarith only [e3, ux2, lx0]
  have impossible : (0:ℝ) < 0 := by
    linear_combination (12938014662928053660206626088348816353/16317223602780336357718295635158009628 : ℝ) * cut0 + (2894815191655355623936399948452722775/16317223602780336357718295635158009628 : ℝ) * cut1 + (1406271782910611437306733363543212243046875/67639721731710917182304220023237956678909888 : ℝ) * cut2 + (601683683915117573076537401445471494721125/67639721731710917182304220023237956678909888 : ℝ) * cut3 + (632359543369237809411595598571606032/4079305900695084089429573908789502407 : ℝ) * w1 + (5150917053601293264375232951130000/4079305900695084089429573908789502407 : ℝ) * w4 + (35173231577323921038939651366362500/4079305900695084089429573908789502407 : ℝ) * w5
  exact (lt_irrefl _ impossible)

theorem constraints : claim0 :=
  check0

end Generated
#print axioms Generated.constraints
#print axioms IndexLaw.trinomials
#print axioms IndexLaw.ratio
#print axioms IndexLaw.cancelGain
#print axioms IndexLaw.orderedInputs
#print axioms IndexLaw.transport
#print axioms IndexLaw.offsets
#print axioms IndexLaw.bendPositive
#print axioms IndexLaw.bendSector
