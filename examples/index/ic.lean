-- Direct exclusions and compact transition witnesses. Selection, input conversion, coverage and
-- inference from the original data are external.
import PhysicsCAS.Index

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 g0 x0 y0 x1 y1 x2 y2 x3 y3 : ℝ,
    0 ≤ z0 →
    0 ≤ z1 →
    0 ≤ z2 →
    0 < g0 →
    0 < x0 →
    0 < y0 →
    (151321/15900 : ℝ) * z0 + (4194304/3975 : ℝ) * z1 + (77986561/3975 : ℝ) * z2 ≤ x0 →
    x0 ≤ (151321/15900 : ℝ) * z0 + (4194304/3975 : ℝ) * z1 + (77986561/3975 : ℝ) * z2 →
    g0*(729147/265 : ℝ) ≤ y0 →
    y0 ≤ g0*(13398845/2544 : ℝ) →
    0 < x1 →
    0 < y1 →
    (3345241/1580 : ℝ) * z1 + (300987801/39500 : ℝ) * z2 ≤ x1 →
    x1 ≤ (3345241/1580 : ℝ) * z1 + (300987801/39500 : ℝ) * z2 →
    g0*(356680996/49375 : ℝ) ≤ y1 →
    y1 ≤ g0*(95199049/7900 : ℝ) →
    0 < x2 →
    0 < y2 →
    (15768841/145900 : ℝ) * z0 + (109474369/36475 : ℝ) * z1 + (27604516/36475 : ℝ) * z2 ≤ x2 →
    x2 ≤ (15768841/145900 : ℝ) * z0 + (109474369/36475 : ℝ) * z1 + (27604516/36475 : ℝ) * z2 →
    g0*(22448644/7295 : ℝ) ≤ y2 →
    y2 ≤ g0*(30529205/5836 : ℝ) →
    0 < x3 →
    0 < y3 →
    (317583/2500 : ℝ) * z0 + (16900321/6300 : ℝ) * z1 + (11363641/17500 : ℝ) * z2 ≤ x3 →
    x3 ≤ (317583/2500 : ℝ) * z0 + (16900321/6300 : ℝ) * z1 + (11363641/17500 : ℝ) * z2 →
    g0*(590101264/196875 : ℝ) ≤ y3 →
    y3 ≤ g0*(4447881/875 : ℝ) →
    (x1 ≤ x0 → y1 ≤ y0) →
    (x1 ≤ x3 → y1 ≤ y3) →
    (x1 ≤ x2 → y1 ≤ y2) → False

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 g0 x0 y0 x1 y1 x2 y2 x3 y3 w0 w1 w2 gp0 xp0 yp0 lx0 ux0 ly0 uy0 xp1 yp1 lx1 ux1 ly1 uy1 xp2 yp2 lx2 ux2 ly2 uy2 xp3 yp3 lx3 ux3 ly3 uy3 law0 law1 law2
  have q0 := IndexLaw.cancelGain (l := (356680996/49375 : ℝ)) (h := (13398845/2544 : ℝ)) (by norm_num) (by norm_num) ly1 uy0
  have e0 := IndexLaw.orderedInputs (by linarith only [q0, yp0] : y0 < y1) law0
  have cut0 : 0 < (-151321/15900 : ℝ) * z0 + (1334066531/1256100 : ℝ) * z1 + (-75361706021/6280500 : ℝ) * z2 := by linarith only [e0, ux1, lx0]
  have q1 := IndexLaw.cancelGain (l := (356680996/49375 : ℝ)) (h := (4447881/875 : ℝ)) (by norm_num) (by norm_num) ly1 uy3
  have e1 := IndexLaw.orderedInputs (by linarith only [q1, yp3] : y3 < y1) law1
  have cut1 : 0 < (-317583/2500 : ℝ) * z0 + (-70343611/124425 : ℝ) * z1 + (2409211349/345625 : ℝ) * z2 := by linarith only [e1, ux1, lx3]
  have q2 := IndexLaw.cancelGain (l := (356680996/49375 : ℝ)) (h := (30529205/5836 : ℝ)) (by norm_num) (by norm_num) ly1 uy2
  have e2 := IndexLaw.orderedInputs (by linarith only [q2, yp2] : y2 < y1) law2
  have cut2 : 0 < (-15768841/145900 : ℝ) * z0 + (-10190367509/11526100 : ℝ) * z1 + (395526066379/57630500 : ℝ) * z2 := by linarith only [e2, ux1, lx2]
  have impossible : (0:ℝ) < 0 := by
    linear_combination (82361076904216304202/224483589324075195745 : ℝ) * cut0 + (23954493305994759585/44896717864815039149 : ℝ) * cut1 + (22350045889885093618/224483589324075195745 : ℝ) * cut2 + (1841450190102073677300831/22448358932407519574500 : ℝ) * w0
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
