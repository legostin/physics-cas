-- Active lower bounds on the common level problem. For a two-signal obstruction,
-- also check the constant witness and the lower bound for all nonnegative gains.
-- Inputs, interval enclosures, LP construction and the physical law remain external.
import PhysicsCAS.Relay

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (34255260000000/102933557094169 : ℝ)^2 + (97066442905831/102933557094169 : ℝ)^2 = 1

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  (30891220000000/102385668682721 : ℝ)^2 + (97614331317279/102385668682721 : ℝ)^2 = 1

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  0 ≤ (368100/203981 : ℝ) ∧ (368100/203981 : ℝ) ≤ (368100/203981 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  ∀ k d : ℝ, (832 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-2849 : ℝ) + k*(83561/50 : ℝ) → (368100/203981 : ℝ) ≤ k

private theorem check3 : claim3 := by
  unfold claim3
  intro k d hl hh
  linarith only [hl,hh]

def claim4 : Prop :=
  ∀ k d : ℝ, (832 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-2849 : ℝ) + k*(83561/50 : ℝ) → (368100/203981 : ℝ) ≤ k

private theorem check4 : claim4 := by
  unfold claim4
  intro k d hl hh
  linarith only [hl,hh]

def claim5 : Prop :=
  0 ≤ (3665230854781507/2039810000000000 : ℝ) ∧ (3665230854781507/2039810000000000 : ℝ) ≤ (3665231483734829/2039810000000000 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  ∀ k d : ℝ, (393647055462527/500000000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-2877936743856453/1000000000000 : ℝ) + k*(83561/50 : ℝ) → (3665230854781507/2039810000000000 : ℝ) ≤ k

private theorem check6 : claim6 := by
  unfold claim6
  intro k d hl hh
  linarith only [hl,hh]

def claim7 : Prop :=
  0 ≤ (1832725181767517/1019905000000000 : ℝ) ∧ (1832725181767517/1019905000000000 : ℝ) ≤ (3665450992488459/2039810000000000 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  ∀ k d : ℝ, (196875332476723/250000000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-1438974516814071/500000000000 : ℝ) + k*(83561/50 : ℝ) → (1832725181767517/1019905000000000 : ℝ) ≤ k

private theorem check8 : claim8 := by
  unfold claim8
  intro k d hl hh
  linarith only [hl,hh]

def claim9 : Prop :=
  0 ≤ (1813554411254099/1019905000000000 : ℝ) ∧ (1813554411254099/1019905000000000 : ℝ) ≤ (3627109360135257/2039810000000000 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  ∀ k d : ℝ, (339606754785977/500000000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-736973828234061/250000000000 : ℝ) + k*(83561/50 : ℝ) → (1813554411254099/1019905000000000 : ℝ) ≤ k

private theorem check10 : claim10 := by
  unfold claim10
  intro k d hl hh
  linarith only [hl,hh]

def claim11 : Prop :=
  0 ≤ (906964351485751/509952500000000 : ℝ) ∧ (906964351485751/509952500000000 : ℝ) ≤ (1813928971785209/1019905000000000 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  ∀ k d : ℝ, (135984179460887/200000000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-2947936508638569/1000000000000 : ℝ) + k*(83561/50 : ℝ) → (906964351485751/509952500000000 : ℝ) ≤ k

private theorem check12 : claim12 := by
  unfold claim12
  intro k d hl hh
  linarith only [hl,hh]

def claim13 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (368100/203981 : ℝ) + (-8916915695703/509952500000000 : ℝ) * c ≤ k → (369200/210663 : ℝ) + (1789049942761/263328750000000 : ℝ) * c ≤ k → (4609223842714195800/2608328603952544171 : ℝ) ≤ k

private theorem check13 : claim13 := by
  unfold claim13
  intro c k hc h0 h1
  linarith only [hc,h0,h1]

def claim14 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (368100/203981 : ℝ) + (35169741215819/2039810000000000 : ℝ) * c ≤ k → (368100/203981 : ℝ) ≤ k

private theorem check14 : claim14 := by
  unfold claim14
  intro c k hc h0
  linarith only [hc,h0]

def claim15 : Prop :=
  0 ≤ (146845222025911/81592400000000 : ℝ) ∧ (146845222025911/81592400000000 : ℝ) ≤ (3671131155577441/2039810000000000 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  ∀ k d : ℝ, (397008498212431/500000000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-2877113554222913/1000000000000 : ℝ) + k*(83561/50 : ℝ) → (146845222025911/81592400000000 : ℝ) ≤ k

private theorem check16 : claim16 := by
  unfold claim16
  intro k d hl hh
  linarith only [hl,hh]

def claim17 : Prop :=
  0 ≤ (1835655518168149/1019905000000000 : ℝ) ∧ (1835655518168149/1019905000000000 : ℝ) ≤ (3671311641266057/2039810000000000 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  ∀ k d : ℝ, (79414326049309/100000000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-359645971980401/125000000000 : ℝ) + k*(83561/50 : ℝ) → (1835655518168149/1019905000000000 : ℝ) ≤ k

private theorem check18 : claim18 := by
  unfold claim18
  intro k d hl hh
  linarith only [hl,hh]

def claim19 : Prop :=
  0 ≤ (113977238153461/63744062500000 : ℝ) ∧ (113977238153461/63744062500000 : ℝ) ≤ (729454427598467/407962000000000 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  ∀ k d : ℝ, (70218967992877/100000000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-1472540970490991/500000000000 : ℝ) + k*(83561/50 : ℝ) → (113977238153461/63744062500000 : ℝ) ≤ k

private theorem check20 : claim20 := by
  unfold claim20
  intro k d hl hh
  linarith only [hl,hh]

def claim21 : Prop :=
  0 ≤ (455985862535491/254976250000000 : ℝ) ∧ (455985862535491/254976250000000 : ℝ) ≤ (3647887417365831/2039810000000000 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  ∀ k d : ℝ, (351310213056431/500000000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-1472633237085533/500000000000 : ℝ) + k*(83561/50 : ℝ) → (455985862535491/254976250000000 : ℝ) ≤ k

private theorem check22 : claim22 := by
  unfold claim22
  intro k d hl hh
  linarith only [hl,hh]

def claim23 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (368100/203981 : ℝ) + (-301666929113/27565000000000 : ℝ) * c ≤ k → (369200/210663 : ℝ) + (2753275260973/351105000000000 : ℝ) * c ≤ k → (3580666394573854550/2018099876835840771 : ℝ) ≤ k

private theorem check23 : claim23 := by
  unfold claim23
  intro c k hc h0 h1
  linarith only [hc,h0,h1]

def claim24 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (368100/203981 : ℝ) + (21913750393773/2039810000000000 : ℝ) * c ≤ k → (368100/203981 : ℝ) ≤ k

private theorem check24 : claim24 := by
  unfold claim24
  intro c k hc h0
  linarith only [hc,h0]

def claim25 : Prop :=
  0 ≤ (580880/416833 : ℝ) ∧ (580880/416833 : ℝ) ≤ (580880/416833 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  ∀ k d : ℝ, (78951400000000000/186565880906193 : ℝ) - k*(3976780000000000/186565880906193 : ℝ) ≤ d → d ≤ (22444600000000000/62188626968731 : ℝ) + k*(4359880000000000/186565880906193 : ℝ) → (580880/416833 : ℝ) ≤ k

private theorem check26 : claim26 := by
  unfold claim26
  intro k d hl hh
  linarith only [hl,hh]

def claim27 : Prop :=
  ∀ k d : ℝ, (78951400000000000/186565880906193 : ℝ) - k*(3976780000000000/186565880906193 : ℝ) ≤ d → d ≤ (22444600000000000/62188626968731 : ℝ) + k*(4359880000000000/186565880906193 : ℝ) → (580880/416833 : ℝ) ≤ k

private theorem check27 : claim27 := by
  unfold claim27
  intro k d hl hh
  linarith only [hl,hh]

def claim28 : Prop :=
  0 ≤ (18477285934144171232499199061/9404700000000000000000000000 : ℝ) ∧ (18477285934144171232499199061/9404700000000000000000000000 : ℝ) ≤ (4619372774354466564488532071/2351175000000000000000000000 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  ∀ k d : ℝ, (8931683812593776400462431569/23320735113274125000000000 : ℝ) - k*(5044820000000000/186565880906193 : ℝ) ≤ d → d ≤ (17658728188868679990400084497/62188626968731000000000000 : ℝ) + k*(4359880000000000/186565880906193 : ℝ) → (18477285934144171232499199061/9404700000000000000000000000 : ℝ) ≤ k

private theorem check29 : claim29 := by
  unfold claim29
  intro k d hl hh
  linarith only [hl,hh]

def claim30 : Prop :=
  0 ≤ (9266984358005528125903798141/4702350000000000000000000000 : ℝ) ∧ (9266984358005528125903798141/4702350000000000000000000000 : ℝ) ≤ (3706834775863666627165128049/1880940000000000000000000000 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  ∀ k d : ℝ, (71489762837995155866547215897/186565880906193000000000000 : ℝ) - k*(5044820000000000/186565880906193 : ℝ) ≤ d → d ≤ (3530386274798939974315974641/12437725393746200000000000 : ℝ) + k*(4359880000000000/186565880906193 : ℝ) → (9266984358005528125903798141/4702350000000000000000000000 : ℝ) ≤ k

private theorem check31 : claim31 := by
  unfold claim31
  intro k d hl hh
  linarith only [hl,hh]

def claim32 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (580880/416833 : ℝ) + (3475455809436532127460323847/8336660000000000000000000000 : ℝ) * c ≤ k → (580880/416833 : ℝ) ≤ k

private theorem check32 : claim32 := by
  unfold claim32
  intro c k hc h0
  linarith only [hc,h0]

def claim33 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (580880/416833 : ℝ) + (-3587616467817066464110958901/8336660000000000000000000000 : ℝ) * c ≤ k → (627310/509641 : ℝ) + (218647904918031014707635237/926620000000000000000000000 : ℝ) * c ≤ k → (9775736629349268395/7586951896514909402 : ℝ) ≤ k

private theorem check33 : claim33 := by
  unfold claim33
  intro c k hc h0 h1
  linarith only [hc,h0,h1]

def claim34 : Prop :=
  0 ≤ (18545049266540415950031794183/9404700000000000000000000000 : ℝ) ∧ (18545049266540415950031794183/9404700000000000000000000000 : ℝ) ≤ (18545246592404400334001694041/9404700000000000000000000000 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  norm_num

def claim35 : Prop :=
  ∀ k d : ℝ, (72091543604336906658534474461/186565880906193000000000000 : ℝ) - k*(5044820000000000/186565880906193 : ℝ) ≤ d → d ≤ (8924415722966081784750446713/31094313484365500000000000 : ℝ) + k*(4359880000000000/186565880906193 : ℝ) → (18545049266540415950031794183/9404700000000000000000000000 : ℝ) ≤ k

private theorem check35 : claim35 := by
  unfold claim35
  intro k d hl hh
  linarith only [hl,hh]

def claim36 : Prop :=
  0 ≤ (4661924213783618350749773933/2351175000000000000000000000 : ℝ) ∧ (4661924213783618350749773933/2351175000000000000000000000 : ℝ) ≤ (9323947090501840815817184497/4702350000000000000000000000 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  norm_num

def claim37 : Prop :=
  ∀ k d : ℝ, (18031925757854145419185167077/46641470226548250000000000 : ℝ) - k*(5044820000000000/186565880906193 : ℝ) ≤ d → d ≤ (557083397669605294518141381/1943394592772843750000000 : ℝ) + k*(4359880000000000/186565880906193 : ℝ) → (4661924213783618350749773933/2351175000000000000000000000 : ℝ) ≤ k

private theorem check37 : claim37 := by
  unfold claim37
  intro k d hl hh
  linarith only [hl,hh]

def claim38 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (580880/416833 : ℝ) + (870215130496032911985554907/2084165000000000000000000000 : ℝ) * c ≤ k → (580880/416833 : ℝ) ≤ k

private theorem check38 : claim38 := by
  unfold claim38
  intro c k hc h0
  linarith only [hc,h0]

def claim39 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (627310/509641 : ℝ) + (-906181789782796728331788693/5096410000000000000000000000 : ℝ) * c ≤ k → (623810/593877 : ℝ) + (49156804103769721073626643/3959180000000000000000000000 : ℝ) * c ≤ k → (6555754905318384050/6171964607619746627 : ℝ) ≤ k

private theorem check39 : claim39 := by
  unfold claim39
  intro c k hc h0 h1
  linarith only [hc,h0,h1]

def claim40 : Prop :=
  |(30599516949800000000000/77766815835771146769 : ℝ)-(79857200000000000/186565880906193 : ℝ)| ≤ (580880/416833 : ℝ)*(11364560000000000/186565880906193 : ℝ)+(0 : ℝ)

private theorem check40 : claim40 := by
  unfold claim40
  norm_num

def claim41 : Prop :=
  |(30599516949800000000000/77766815835771146769 : ℝ)-(80216600000000000/186565880906193 : ℝ)| ≤ (580880/416833 : ℝ)*(5044820000000000/186565880906193 : ℝ)+(0 : ℝ)

private theorem check41 : claim41 := by
  unfold claim41
  norm_num

def claim42 : Prop :=
  |(30599516949800000000000/77766815835771146769 : ℝ)-(77543600000000000/186565880906193 : ℝ)| ≤ (580880/416833 : ℝ)*(1891400000000000/62188626968731 : ℝ)+(0 : ℝ)

private theorem check42 : claim42 := by
  unfold claim42
  norm_num

def claim43 : Prop :=
  |(30599516949800000000000/77766815835771146769 : ℝ)-(75233600000000000/186565880906193 : ℝ)| ≤ (580880/416833 : ℝ)*(1307760000000000/62188626968731 : ℝ)+(0 : ℝ)

private theorem check43 : claim43 := by
  unfold claim43
  norm_num

def claim44 : Prop :=
  |(30599516949800000000000/77766815835771146769 : ℝ)-(78951400000000000/186565880906193 : ℝ)| ≤ (580880/416833 : ℝ)*(3976780000000000/186565880906193 : ℝ)+(0 : ℝ)

private theorem check44 : claim44 := by
  unfold claim44
  norm_num

def claim45 : Prop :=
  |(30599516949800000000000/77766815835771146769 : ℝ)-(67403800000000000/186565880906193 : ℝ)| ≤ (580880/416833 : ℝ)*(6044600000000000/186565880906193 : ℝ)+(0 : ℝ)

private theorem check45 : claim45 := by
  unfold claim45
  norm_num

def claim46 : Prop :=
  |(30599516949800000000000/77766815835771146769 : ℝ)-(74955200000000000/186565880906193 : ℝ)| ≤ (580880/416833 : ℝ)*(6427180000000000/186565880906193 : ℝ)+(0 : ℝ)

private theorem check46 : claim46 := by
  unfold claim46
  norm_num

def claim47 : Prop :=
  |(30599516949800000000000/77766815835771146769 : ℝ)-(22444600000000000/62188626968731 : ℝ)| ≤ (580880/416833 : ℝ)*(4359880000000000/186565880906193 : ℝ)+(0 : ℝ)

private theorem check47 : claim47 := by
  unfold claim47
  norm_num

def claim48 : Prop :=
  |(30599516949800000000000/77766815835771146769 : ℝ)-(72518600000000000/186565880906193 : ℝ)| ≤ (580880/416833 : ℝ)*(5776180000000000/186565880906193 : ℝ)+(0 : ℝ)

private theorem check48 : claim48 := by
  unfold claim48
  norm_num

def claim49 : Prop :=
  |(30599516949800000000000/77766815835771146769 : ℝ)-(79880000000000000/186565880906193 : ℝ)| ≤ (580880/416833 : ℝ)*(5832940000000000/186565880906193 : ℝ)+(0 : ℝ)

private theorem check49 : claim49 := by
  unfold claim49
  norm_num

def claim50 : Prop :=
  |(30599516949800000000000/77766815835771146769 : ℝ)-(76240000000000000/186565880906193 : ℝ)| ≤ (580880/416833 : ℝ)*(1489160000000000/62188626968731 : ℝ)+(0 : ℝ)

private theorem check50 : claim50 := by
  unfold claim50
  norm_num

def claim51 : Prop :=
  0 < (3475455809436532127460323847/8336660000000000000000000000 : ℝ) ∧ 0 < (870215130496032911985554907/2084165000000000000000000000 : ℝ)

private theorem check51 : claim51 := by
  unfold claim51
  norm_num

def claim52 : Prop :=
  ∀ A B k d x y u v : ℝ, 0 ≤ A → 0 ≤ B →
    x ≤ (126449638321/1562500000 : ℝ) → (99556339797719/1000000000000 : ℝ) ≤ y → u ≤ (15388849182939/200000000000 : ℝ) → (95601786645491/1000000000000 : ℝ) ≤ v →
    RelayLaw.Gate (78951400000000000/186565880906193 : ℝ) (3976780000000000/186565880906193 : ℝ) (0 : ℝ) k (d+(A*x+B*u)) →
    RelayLaw.Gate (22444600000000000/62188626968731 : ℝ) (4359880000000000/186565880906193 : ℝ) (0 : ℝ) k (d+(A*y+B*v)) →
    (580880/416833 : ℝ) + A*(3475455809436532127460323847/8336660000000000000000000000 : ℝ) + B*(870215130496032911985554907/2084165000000000000000000000 : ℝ) ≤ k

private theorem check52 : claim52 := by
  unfold claim52
  intro A B k d x y u v hA hB hx hy hu hv hr hs
  exact RelayLaw.mix (by norm_num) (by norm_num) hA hB
    (by linarith only [hx,hy]) (by linarith only [hu,hv]) hr hs

theorem constraints : (((((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ ((claim9 ∧ claim10) ∧ (claim11 ∧ claim12)))) ∧ (((claim13 ∧ (claim14 ∧ claim15)) ∧ (claim16 ∧ (claim17 ∧ claim18))) ∧ ((claim19 ∧ (claim20 ∧ claim21)) ∧ ((claim22 ∧ claim23) ∧ (claim24 ∧ claim25))))) ∧ ((((claim26 ∧ (claim27 ∧ claim28)) ∧ (claim29 ∧ (claim30 ∧ claim31))) ∧ ((claim32 ∧ (claim33 ∧ claim34)) ∧ ((claim35 ∧ claim36) ∧ (claim37 ∧ claim38)))) ∧ (((claim39 ∧ (claim40 ∧ claim41)) ∧ ((claim42 ∧ claim43) ∧ (claim44 ∧ claim45))) ∧ ((claim46 ∧ (claim47 ∧ claim48)) ∧ ((claim49 ∧ claim50) ∧ (claim51 ∧ claim52)))))) :=
  ⟨⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨⟨check9, check10⟩, ⟨check11, check12⟩⟩⟩⟩, ⟨⟨⟨check13, ⟨check14, check15⟩⟩, ⟨check16, ⟨check17, check18⟩⟩⟩, ⟨⟨check19, ⟨check20, check21⟩⟩, ⟨⟨check22, check23⟩, ⟨check24, check25⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check26, ⟨check27, check28⟩⟩, ⟨check29, ⟨check30, check31⟩⟩⟩, ⟨⟨check32, ⟨check33, check34⟩⟩, ⟨⟨check35, check36⟩, ⟨check37, check38⟩⟩⟩⟩, ⟨⟨⟨check39, ⟨check40, check41⟩⟩, ⟨⟨check42, check43⟩, ⟨check44, check45⟩⟩⟩, ⟨⟨check46, ⟨check47, check48⟩⟩, ⟨⟨check49, check50⟩, ⟨check51, check52⟩⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms RelayLaw.necessary
#print axioms RelayLaw.sufficient
#print axioms RelayLaw.every
#print axioms RelayLaw.pairs
#print axioms RelayLaw.inverse
#print axioms RelayLaw.lower
#print axioms RelayLaw.adverse
#print axioms RelayLaw.cone
#print axioms RelayLaw.mix
#print axioms RelayLaw.retain
