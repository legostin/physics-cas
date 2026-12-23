-- Direct exclusions and compact transition witnesses. Selection, input conversion, coverage and
-- inference from the original data are external.
import PhysicsCAS.Index

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 g0 x0 y0 x1 y1 : ℝ,
    0 ≤ z0 →
    0 ≤ z1 →
    0 < g0 →
    0 < x0 →
    0 < y0 →
    (27889/135 : ℝ) * z0 + (119716/375 : ℝ) * z1 ≤ x0 →
    x0 ≤ (27889/135 : ℝ) * z0 + (119716/375 : ℝ) * z1 →
    g0*(223729/675 : ℝ) ≤ y0 →
    y0 ≤ g0*(11907/16 : ℝ) →
    0 < x1 →
    0 < y1 →
    (1825/32 : ℝ) * z0 + (62001/2336 : ℝ) * z1 ≤ x1 →
    x1 ≤ (1825/32 : ℝ) * z0 + (62001/2336 : ℝ) * z1 →
    g0*(30393169/73000 : ℝ) ≤ y1 →
    y1 ≤ g0*(38031889/46720 : ℝ) →
    IndexLaw.Sector x1 x0 y1 y0 →
    0 < (27889/135 : ℝ) * z0 + (119716/375 : ℝ) * z1 → False

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 g0 x0 y0 x1 y1 w0 w1 gp0 xp0 yp0 lx0 ux0 ly0 uy0 xp1 yp1 lx1 ux1 ly1 uy1 law0 cut1
  have q0 := IndexLaw.cancelGain (l := (30393169/73000 : ℝ)) (h := (11907/16 : ℝ)) (by norm_num) (by norm_num) ly1 uy0
  have e0 := IndexLaw.ratio xp0 yp0 (by norm_num : 0 < (30393169/73000 : ℝ)/(11907/16 : ℝ)) q0 law0
  norm_num [min_def] at e0
  have cut0 : 0 ≤ (-389089760473580122937/50998123970167500000 : ℝ) * z0 + (-10395228043257658283153/141661455472687500000 : ℝ) * z1 := by linarith only [e0, ux1, lx0]
  have impossible : (0:ℝ) < 0 := by
    linear_combination (10535456884474084500000/10924546644947664622937 : ℝ) * cut0 + (389089760473580122937/10924546644947664622937 : ℝ) * cut1 + (648885987022820570296875/10924546644947664622937 : ℝ) * w1
  exact (lt_irrefl _ impossible)

def claim1 : Prop :=
  ∀ z0 z1 g0 x0 y0 x1 y1 : ℝ,
    0 ≤ z0 →
    0 ≤ z1 →
    0 < g0 →
    0 < x0 →
    0 < y0 →
    (408608/1025 : ℝ) * z0 + (400689/2050 : ℝ) * z1 ≤ x0 →
    x0 ≤ (408608/1025 : ℝ) * z0 + (400689/2050 : ℝ) * z1 →
    g0*(97682/205 : ℝ) ≤ y0 →
    y0 ≤ g0*(305045/328 : ℝ) →
    0 < x1 →
    0 < y1 →
    (5121169/24700 : ℝ) * z0 + (223093/1900 : ℝ) * z1 ≤ x1 →
    x1 ≤ (5121169/24700 : ℝ) * z0 + (223093/1900 : ℝ) * z1 →
    g0*(1036324/1235 : ℝ) ≤ y1 →
    y1 ≤ g0*(109265/76 : ℝ) →
    IndexLaw.Sector x1 x0 y1 y0 →
    0 < (408608/1025 : ℝ) * z0 + (400689/2050 : ℝ) * z1 → False

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 g0 x0 y0 x1 y1 w0 w1 gp0 xp0 yp0 lx0 ux0 ly0 uy0 xp1 yp1 lx1 ux1 ly1 uy1 law0 cut1
  have q0 := IndexLaw.cancelGain (l := (1036324/1235 : ℝ)) (h := (305045/328 : ℝ)) (by norm_num) (by norm_num) ly1 uy0
  have e0 := IndexLaw.ratio xp0 yp0 (by norm_num : 0 < (1036324/1235 : ℝ)/(305045/328 : ℝ)) q0 law0
  norm_num [min_def] at e0
  have cut0 : 0 ≤ (-1663359334895612589993/14192592613983062500 : ℝ) * z0 + (-591898888267069330697/14192592613983062500 : ℝ) * z1 := by linarith only [e0, ux1, lx0]
  have impossible : (0:ℝ) < 0 := by
    linear_combination (113736314838085186601250/138004169257035029159827 : ℝ) * cut0 + (24267854418949842558577/138004169257035029159827 : ℝ) * cut1 + (664656533330642846970275/25091667137642732574514 : ℝ) * w0
  exact (lt_irrefl _ impossible)

def claim2 : Prop :=
  ∀ z0 z1 g0 x0 y0 x1 y1 : ℝ,
    0 ≤ z0 →
    0 ≤ z1 →
    0 < g0 →
    0 < x0 →
    0 < y0 →
    (47251876/5575 : ℝ) * z1 ≤ x0 →
    x0 ≤ (47251876/5575 : ℝ) * z1 →
    g0*(46799281/27875 : ℝ) ≤ y0 →
    y0 ≤ g0*(63664441/17840 : ℝ) →
    0 < x1 →
    0 < y1 →
    (146119744/21175 : ℝ) * z1 ≤ x1 →
    x1 ≤ (146119744/21175 : ℝ) * z1 →
    g0*(784224016/105875 : ℝ) ≤ y1 →
    y1 ≤ g0*(51108201/4235 : ℝ) →
    (x1 ≤ x0 → y1 ≤ y0) → False

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 z1 g0 x0 y0 x1 y1 w0 w1 gp0 xp0 yp0 lx0 ux0 ly0 uy0 xp1 yp1 lx1 ux1 ly1 uy1 law0
  have q0 := IndexLaw.cancelGain (l := (784224016/105875 : ℝ)) (h := (63664441/17840 : ℝ)) (by norm_num) (by norm_num) ly1 uy0
  have e0 := IndexLaw.orderedInputs (by linarith only [q0, yp0] : y0 < y1) law0
  have cut0 : 0 < (-1487527212/944405 : ℝ) * z1 := by linarith only [e0, ux1, lx0]
  have impossible : (0:ℝ) < 0 := by
    linear_combination (1 : ℝ) * cut0 + (1487527212/944405 : ℝ) * w1
  exact (lt_irrefl _ impossible)

def claim3 : Prop :=
  ∀ z0 z1 g0 x0 y0 x1 y1 : ℝ,
    0 ≤ z0 →
    0 ≤ z1 →
    0 < g0 →
    0 < x0 →
    0 < y0 →
    (47251876/5575 : ℝ) * z1 ≤ x0 →
    x0 ≤ (47251876/5575 : ℝ) * z1 →
    g0*(46799281/27875 : ℝ) ≤ y0 →
    y0 ≤ g0*(63664441/17840 : ℝ) →
    0 < x1 →
    0 < y1 →
    (146119744/21175 : ℝ) * z1 ≤ x1 →
    x1 ≤ (146119744/21175 : ℝ) * z1 →
    g0*(784224016/105875 : ℝ) ≤ y1 →
    y1 ≤ g0*(51108201/4235 : ℝ) →
    IndexLaw.Sector x1 x0 y1 y0 →
    0 < (47251876/5575 : ℝ) * z1 → False

private theorem check3 : claim3 := by
  unfold claim3
  intro z0 z1 g0 x0 y0 x1 y1 w0 w1 gp0 xp0 yp0 lx0 ux0 ly0 uy0 xp1 yp1 lx1 ux1 ly1 uy1 law0 cut1
  have q0 := IndexLaw.cancelGain (l := (784224016/105875 : ℝ)) (h := (63664441/17840 : ℝ)) (by norm_num) (by norm_num) ly1 uy0
  have e0 := IndexLaw.ratio xp0 yp0 (by norm_num : 0 < (784224016/105875 : ℝ)/(63664441/17840 : ℝ)) q0 law0
  norm_num [min_def] at e0
  have cut0 : 0 ≤ (-360331099843486656/33702363454375 : ℝ) * z1 := by linarith only [e0, ux1, lx0]
  have impossible : (0:ℝ) < 0 := by
    linear_combination (15924998988530591575/36013457804804972647 : ℝ) * cut0 + (20088458816274381072/36013457804804972647 : ℝ) * cut1
  exact (lt_irrefl _ impossible)

def claim4 : Prop :=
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

private theorem check4 : claim4 := by
  unfold claim4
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

def claim5 : Prop :=
  ∀ z0 z1 z2 g0 x0 y0 x1 y1 x2 y2 : ℝ,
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
    IndexLaw.Sector x1 x0 y1 y0 →
    0 < (151321/15900 : ℝ) * z0 + (4194304/3975 : ℝ) * z1 + (77986561/3975 : ℝ) * z2 →
    IndexLaw.Sector x1 x2 y1 y2 → False

private theorem check5 : claim5 := by
  unfold claim5
  intro z0 z1 z2 g0 x0 y0 x1 y1 x2 y2 w0 w1 w2 gp0 xp0 yp0 lx0 ux0 ly0 uy0 xp1 yp1 lx1 ux1 ly1 uy1 xp2 yp2 lx2 ux2 ly2 uy2 law0 cut1 law2
  have q0 := IndexLaw.cancelGain (l := (356680996/49375 : ℝ)) (h := (13398845/2544 : ℝ)) (by norm_num) (by norm_num) ly1 uy0
  have e0 := IndexLaw.ratio xp0 yp0 (by norm_num : 0 < (356680996/49375 : ℝ)/(13398845/2544 : ℝ)) q0 law0
  norm_num [min_def] at e0
  have cut0 : 0 ≤ (-215893299982864/16539199296875 : ℝ) * z0 + (44324066837971449/66156797187500 : ℝ) * z1 + (-1276133640572833759/66156797187500 : ℝ) * z2 := by linarith only [e0, ux1, lx0]
  have q2 := IndexLaw.cancelGain (l := (356680996/49375 : ℝ)) (h := (30529205/5836 : ℝ)) (by norm_num) (by norm_num) ly1 uy2
  have e2 := IndexLaw.ratio xp2 yp2 (by norm_num : 0 < (356680996/49375 : ℝ)/(30529205/5836 : ℝ)) q2 law2
  norm_num [min_def] at e2
  have cut2 : 0 ≤ (-114784610482564/769071171875 : ℝ) * z0 + (-6236943739165791/3076284687500 : ℝ) * z1 + (20226095606691401/3076284687500 : ℝ) * z2 := by linarith only [e2, ux1, lx2]
  have impossible : (0:ℝ) < 0 := by
    linear_combination (75581783894658336831821739413065625/185929071620475126859245866533680144 : ℝ) * cut0 + (214264246267787790778177701/709513902056060917814815201 : ℝ) * cut1 + (7742722002885145078173122100390625/26561295945782160979892266647668592 : ℝ) * cut2 + (65189493787239964956932085775/1419027804112121835629630402 : ℝ) * w0
  exact (lt_irrefl _ impossible)

def claim6 : Prop :=
  ∀ z0 z1 g0 x0 y0 x1 y1 : ℝ,
    0 ≤ z0 →
    0 ≤ z1 →
    0 < g0 →
    0 < x0 →
    0 < y0 →
    (-51529/3400 : ℝ) * z0 + (17614809/3400 : ℝ) * z1 ≤ x0 →
    x0 ≤ (-51529/3400 : ℝ) * z0 + (17614809/3400 : ℝ) * z1 →
    g0*(223112/85 : ℝ) ≤ y0 →
    y0 ≤ g0*(88360/17 : ℝ) →
    0 < x1 →
    0 < y1 →
    (-31329/1184 : ℝ) * z0 + (36566209/7400 : ℝ) * z1 ≤ x1 →
    x1 ≤ (-31329/1184 : ℝ) * z0 + (36566209/7400 : ℝ) * z1 →
    g0*(963272/185 : ℝ) ≤ y1 →
    y1 ≤ g0*(320410/37 : ℝ) →
    (x1 ≤ x0 → y1 ≤ y0) → False

private theorem check6 : claim6 := by
  unfold claim6
  intro z0 z1 g0 x0 y0 x1 y1 w0 w1 gp0 xp0 yp0 lx0 ux0 ly0 uy0 xp1 yp1 lx1 ux1 ly1 uy1 law0
  have q0 := IndexLaw.cancelGain (l := (963272/185 : ℝ)) (h := (88360/17 : ℝ)) (by norm_num) (by norm_num) ly1 uy0
  have e0 := IndexLaw.orderedInputs (by linarith only [q0, yp0] : y0 < y1) law0
  have cut0 : 0 < (-5688533/503200 : ℝ) * z0 + (-1506119/6290 : ℝ) * z1 := by linarith only [e0, ux1, lx0]
  have impossible : (0:ℝ) < 0 := by
    linear_combination (1 : ℝ) * cut0 + (5688533/503200 : ℝ) * w0 + (1506119/6290 : ℝ) * w1
  exact (lt_irrefl _ impossible)

def claim7 : Prop :=
  ∀ z0 z1 g0 x0 y0 x1 y1 : ℝ,
    0 ≤ z0 →
    0 ≤ z1 →
    0 < g0 →
    0 < x0 →
    0 < y0 →
    (-51529/3400 : ℝ) * z0 + (17614809/3400 : ℝ) * z1 ≤ x0 →
    x0 ≤ (-51529/3400 : ℝ) * z0 + (17614809/3400 : ℝ) * z1 →
    g0*(223112/85 : ℝ) ≤ y0 →
    y0 ≤ g0*(88360/17 : ℝ) →
    0 < x1 →
    0 < y1 →
    (-375769/13200 : ℝ) * z0 + (18809569/3300 : ℝ) * z1 ≤ x1 →
    x1 ≤ (-375769/13200 : ℝ) * z0 + (18809569/3300 : ℝ) * z1 →
    g0*(69360/11 : ℝ) ≤ y1 →
    y1 ≤ g0*(351125/33 : ℝ) →
    IndexLaw.Sector x1 x0 y1 y0 →
    0 < (-51529/3400 : ℝ) * z0 + (17614809/3400 : ℝ) * z1 → False

private theorem check7 : claim7 := by
  unfold claim7
  intro z0 z1 g0 x0 y0 x1 y1 w0 w1 gp0 xp0 yp0 lx0 ux0 ly0 uy0 xp1 yp1 lx1 ux1 ly1 uy1 law0 cut1
  have q0 := IndexLaw.cancelGain (l := (69360/11 : ℝ)) (h := (88360/17 : ℝ)) (by norm_num) (by norm_num) ly1 uy0
  have e0 := IndexLaw.ratio xp0 yp0 (by norm_num : 0 < (69360/11 : ℝ)/(88360/17 : ℝ)) q0 law0
  norm_num [min_def] at e0
  have cut0 : 0 ≤ (-58793201/5831760 : ℝ) * z0 + (-96949552/165675 : ℝ) * z1 := by linarith only [e0, ux1, lx0]
  have impossible : (0:ℝ) < 0 := by
    linear_combination (116733339243/129918478315 : ℝ) * cut0 + (13185139072/129918478315 : ℝ) * cut1 + (6057400600409453/571641304586000 : ℝ) * w0
  exact (lt_irrefl _ impossible)

def claim8 : Prop :=
  ∀ z0 z1 g0 x0 y0 x1 y1 : ℝ,
    0 ≤ z0 →
    0 ≤ z1 →
    0 < g0 →
    0 < x0 →
    0 < y0 →
    (100/123 : ℝ) * z0 + (31719424/3075 : ℝ) * z1 ≤ x0 →
    x0 ≤ (100/123 : ℝ) * z0 + (31719424/3075 : ℝ) * z1 →
    g0*(36493681/15375 : ℝ) ≤ y0 →
    y0 ≤ g0*(15773547/3280 : ℝ) →
    0 < x1 →
    0 < y1 →
    (4/491 : ℝ) * z0 + (394459321/49100 : ℝ) * z1 ≤ x1 →
    x1 ≤ (4/491 : ℝ) * z0 + (394459321/49100 : ℝ) * z1 →
    g0*(334304656/61375 : ℝ) ≤ y1 →
    y1 ≤ g0*(25290841/2455 : ℝ) →
    (x1 ≤ x0 → y1 ≤ y0) → False

private theorem check8 : claim8 := by
  unfold claim8
  intro z0 z1 g0 x0 y0 x1 y1 w0 w1 gp0 xp0 yp0 lx0 ux0 ly0 uy0 xp1 yp1 lx1 ux1 ly1 uy1 law0
  have q0 := IndexLaw.cancelGain (l := (334304656/61375 : ℝ)) (h := (15773547/3280 : ℝ)) (by norm_num) (by norm_num) ly1 uy0
  have e0 := IndexLaw.orderedInputs (by linarith only [q0, yp0] : y0 < y1) law0
  have cut0 : 0 < (-48608/60393 : ℝ) * z0 + (-13778452253/6039300 : ℝ) * z1 := by linarith only [e0, ux1, lx0]
  have impossible : (0:ℝ) < 0 := by
    linear_combination (1 : ℝ) * cut0 + (48608/60393 : ℝ) * w0 + (13778452253/6039300 : ℝ) * w1
  exact (lt_irrefl _ impossible)

def claim9 : Prop :=
  ∀ z0 z1 g0 x0 y0 x1 y1 : ℝ,
    0 ≤ z0 →
    0 ≤ z1 →
    0 < g0 →
    0 < x0 →
    0 < y0 →
    (100/123 : ℝ) * z0 + (31719424/3075 : ℝ) * z1 ≤ x0 →
    x0 ≤ (100/123 : ℝ) * z0 + (31719424/3075 : ℝ) * z1 →
    g0*(36493681/15375 : ℝ) ≤ y0 →
    y0 ≤ g0*(15773547/3280 : ℝ) →
    0 < x1 →
    0 < y1 →
    (4/491 : ℝ) * z0 + (394459321/49100 : ℝ) * z1 ≤ x1 →
    x1 ≤ (4/491 : ℝ) * z0 + (394459321/49100 : ℝ) * z1 →
    g0*(334304656/61375 : ℝ) ≤ y1 →
    y1 ≤ g0*(25290841/2455 : ℝ) →
    IndexLaw.Sector x1 x0 y1 y0 →
    0 < (100/123 : ℝ) * z0 + (31719424/3075 : ℝ) * z1 → False

private theorem check9 : claim9 := by
  unfold claim9
  intro z0 z1 g0 x0 y0 x1 y1 w0 w1 gp0 xp0 yp0 lx0 ux0 ly0 uy0 xp1 yp1 lx1 ux1 ly1 uy1 law0 cut1
  have q0 := IndexLaw.cancelGain (l := (334304656/61375 : ℝ)) (h := (15773547/3280 : ℝ)) (by norm_num) (by norm_num) ly1 uy0
  have e0 := IndexLaw.ratio xp0 yp0 (by norm_num : 0 < (334304656/61375 : ℝ)/(15773547/3280 : ℝ)) q0 law0
  norm_num [min_def] at e0
  have cut0 : 0 ≤ (-21206215420/23234434731 : ℝ) * z0 + (-212001174292022191/58086086827500 : ℝ) * z1 := by linarith only [e0, ux1, lx0]
  have impossible : (0:ℝ) < 0 := by
    linear_combination (24566096221097164800/33258144367070074631 : ℝ) * cut0 + (8692048145972909831/33258144367070074631 : ℝ) * cut1 + (15354925468343196300/33258144367070074631 : ℝ) * w0
  exact (lt_irrefl _ impossible)

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 ∧ claim4 ∧ claim5 ∧ claim6 ∧ claim7 ∧ claim8 ∧ claim9 :=
  ⟨check0, check1, check2, check3, check4, check5, check6, check7, check8, check9⟩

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
