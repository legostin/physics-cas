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
  0 ≤ (3656801680510633/2039810000000000 : ℝ) ∧ (3656801680510633/2039810000000000 : ℝ) ≤ (98832492792239/55130000000000 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  ∀ k d : ℝ, (782001537559591/1000000000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-1437400071475521/500000000000 : ℝ) + k*(83561/50 : ℝ) → (3656801680510633/2039810000000000 : ℝ) ≤ k

private theorem check6 : claim6 := by
  unfold claim6
  intro k d hl hh
  linarith only [hl,hh]

def claim7 : Prop :=
  0 ≤ (91724457250289/50995250000000 : ℝ) ∧ (91724457250289/50995250000000 : ℝ) ≤ (3668978842815743/2039810000000000 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  ∀ k d : ℝ, (791023775259309/1000000000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-2877954514752251/1000000000000 : ℝ) + k*(83561/50 : ℝ) → (91724457250289/50995250000000 : ℝ) ≤ k

private theorem check8 : claim8 := by
  unfold claim8
  intro k d hl hh
  linarith only [hl,hh]

def claim9 : Prop :=
  0 ≤ (89957489495201/50995250000000 : ℝ) ∧ (89957489495201/50995250000000 : ℝ) ≤ (359830146907043/203981000000000 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  ∀ k d : ℝ, (165281187908619/250000000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-734293707043391/250000000000 : ℝ) + k*(83561/50 : ℝ) → (89957489495201/50995250000000 : ℝ) ≤ k

private theorem check10 : claim10 := by
  unfold claim10
  intro k d hl hh
  linarith only [hl,hh]

def claim11 : Prop :=
  0 ≤ (3639914482970331/2039810000000000 : ℝ) ∧ (3639914482970331/2039810000000000 : ℝ) ≤ (3639916372239461/2039810000000000 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  ∀ k d : ℝ, (691959241986849/1000000000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-1473977620491741/500000000000 : ℝ) + k*(83561/50 : ℝ) → (3639914482970331/2039810000000000 : ℝ) ≤ k

private theorem check12 : claim12 := by
  unfold claim12
  intro k d hl hh
  linarith only [hl,hh]

def claim13 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (368100/203981 : ℝ) + (-54733309098157/2039810000000000 : ℝ) * c ≤ k → (369200/210663 : ℝ) + (1129986294667/421326000000000 : ℝ) * c ≤ k → (11143638747187088950/6341380883203697363 : ℝ) ≤ k

private theorem check13 : claim13 := by
  unfold claim13
  intro c k hc h0 h1
  linarith only [hc,h0,h1]

def claim14 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (368100/203981 : ℝ) + (21242362001/1593601562500 : ℝ) * c ≤ k → (368100/203981 : ℝ) ≤ k

private theorem check14 : claim14 := by
  unfold claim14
  intro c k hc h0
  linarith only [hc,h0]

def claim15 : Prop :=
  0 ≤ (3662367134942453/2039810000000000 : ℝ) ∧ (3662367134942453/2039810000000000 : ℝ) ≤ (3662367666628581/2039810000000000 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  ∀ k d : ℝ, (157678316992197/200000000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-718493887495367/250000000000 : ℝ) + k*(83561/50 : ℝ) → (3662367134942453/2039810000000000 : ℝ) ≤ k

private theorem check16 : claim16 := by
  unfold claim16
  intro k d hl hh
  linarith only [hl,hh]

def claim17 : Prop :=
  0 ≤ (3672412053690607/2039810000000000 : ℝ) ∧ (3672412053690607/2039810000000000 : ℝ) ≤ (367241258537839/203981000000000 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  ∀ k d : ℝ, (159007631835861/200000000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-1438686947255651/500000000000 : ℝ) + k*(83561/50 : ℝ) → (3672412053690607/2039810000000000 : ℝ) ≤ k

private theorem check18 : claim18 := by
  unfold claim18
  intro k d hl hh
  linarith only [hl,hh]

def claim19 : Prop :=
  0 ≤ (9043300332197/5099525000000 : ℝ) ∧ (9043300332197/5099525000000 : ℝ) ≤ (1808660974987329/1019905000000000 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  ∀ k d : ℝ, (170740860483961/250000000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-733589172735739/250000000000 : ℝ) + k*(83561/50 : ℝ) → (9043300332197/5099525000000 : ℝ) ≤ k

private theorem check20 : claim20 := by
  unfold claim20
  intro k d hl hh
  linarith only [hl,hh]

def claim21 : Prop :=
  0 ≤ (1825824874136719/1019905000000000 : ℝ) ∧ (1825824874136719/1019905000000000 : ℝ) ≤ (730330313074989/407962000000000 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  ∀ k d : ℝ, (705678840868143/1000000000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-589194181481059/200000000000 : ℝ) + k*(83561/50 : ℝ) → (1825824874136719/1019905000000000 : ℝ) ≤ k

private theorem check22 : claim22 := by
  unfold claim22
  intro k d hl hh
  linarith only [hl,hh]

def claim23 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (368100/203981 : ℝ) + (-526812596959/25497625000000 : ℝ) * c ≤ k → (369200/210663 : ℝ) + (89162549153/43888125000000 : ℝ) * c ≤ k → (267739564253992975/152365502095550841 : ℝ) ≤ k

private theorem check23 : claim23 := by
  unfold claim23
  intro c k hc h0 h1
  linarith only [hc,h0,h1]

def claim24 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (368100/203981 : ℝ) + (485589111927/50995250000000 : ℝ) * c ≤ k → (368100/203981 : ℝ) ≤ k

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
  0 ≤ (4434074561498534294777112869/2351175000000000000000000000 : ℝ) ∧ (4434074561498534294777112869/2351175000000000000000000000 : ℝ) ≤ (4434119642401136826994525769/2351175000000000000000000000 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  ∀ k d : ℝ, (7077167681552487421209625481/18656588090619300000000000 : ℝ) - k*(5044820000000000/186565880906193 : ℝ) ≤ d → d ≤ (8839229761588456172164633889/31094313484365500000000000 : ℝ) + k*(4359880000000000/186565880906193 : ℝ) → (4434074561498534294777112869/2351175000000000000000000000 : ℝ) ≤ k

private theorem check29 : claim29 := by
  unfold claim29
  intro k d hl hh
  linarith only [hl,hh]

def claim30 : Prop :=
  0 ≤ (4125166252450154347971408709/1880940000000000000000000000 : ℝ) ∧ (4125166252450154347971408709/1880940000000000000000000000 : ℝ) ≤ (412520231714928877039387729/188094000000000000000000000 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  ∀ k d : ℝ, (18019180438725153903008976473/46641470226548250000000000 : ℝ) - k*(5044820000000000/186565880906193 : ℝ) ≤ d → d ≤ (17150296830883281290726287449/62188626968731000000000000 : ℝ) + k*(4359880000000000/186565880906193 : ℝ) → (4125166252450154347971408709/1880940000000000000000000000 : ℝ) ≤ k

private theorem check31 : claim31 := by
  unfold claim31
  intro k d hl hh
  linarith only [hl,hh]

def claim32 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (580880/416833 : ℝ) + (895222608673648123000394223/4168330000000000000000000000 : ℝ) * c ≤ k → (580880/416833 : ℝ) ≤ k

private theorem check32 : claim32 := by
  unfold claim32
  intro c k hc h0
  linarith only [hc,h0]

def claim33 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (627310/509641 : ℝ) + (-343077954039610823615039637/2038564000000000000000000000 : ℝ) * c ≤ k → (623810/593877 : ℝ) + (702672517925951126673885731/3959180000000000000000000000 : ℝ) * c ≤ k → (6411830964447841880/5609446632241453303 : ℝ) ≤ k

private theorem check33 : claim33 := by
  unfold claim33
  intro c k hc h0 h1
  linarith only [hc,h0,h1]

def claim34 : Prop :=
  0 ≤ (3245635959890686384174461853/1880940000000000000000000000 : ℝ) ∧ (3245635959890686384174461853/1880940000000000000000000000 : ℝ) ≤ (4057088308644736904190253499/2351175000000000000000000000 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  norm_num

def claim35 : Prop :=
  ∀ k d : ℝ, (71057318385774265053283159277/186565880906193000000000000 : ℝ) - k*(5044820000000000/186565880906193 : ℝ) ≤ d → d ≤ (4569094882193402761034237501/15547156742182750000000000 : ℝ) + k*(4359880000000000/186565880906193 : ℝ) → (3245635959890686384174461853/1880940000000000000000000000 : ℝ) ≤ k

private theorem check35 : claim35 := by
  unfold claim35
  intro k d hl hh
  linarith only [hl,hh]

def claim36 : Prop :=
  0 ≤ (10288671870346956537384840841/4702350000000000000000000000 : ℝ) ∧ (10288671870346956537384840841/4702350000000000000000000000 : ℝ) ≤ (10288758588182193854392688083/4702350000000000000000000000 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  norm_num

def claim37 : Prop :=
  ∀ k d : ℝ, (72526161130714277012677723109/186565880906193000000000000 : ℝ) - k*(5044820000000000/186565880906193 : ℝ) ≤ d → d ≤ (17316272463340121312636013809/62188626968731000000000000 : ℝ) + k*(4359880000000000/186565880906193 : ℝ) → (10288671870346956537384840841/4702350000000000000000000000 : ℝ) ≤ k

private theorem check37 : claim37 := by
  unfold claim37
  intro k d hl hh
  linarith only [hl,hh]

def claim38 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (580880/416833 : ℝ) + (172270603519948893708844617/8336660000000000000000000000 : ℝ) * c ≤ k → (580880/416833 : ℝ) ≤ k

private theorem check38 : claim38 := by
  unfold claim38
  intro c k hc h0
  linarith only [hc,h0]

def claim39 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (623810/593877 : ℝ) + (-86665480084811793326991967/3959180000000000000000000000 : ℝ) * c ≤ k → (76/57325 : ℝ) + (3606907236044925484893973151/5732500000000000000000000000 : ℝ) * c ≤ k → (18091118193491102495/17821431637517069196 : ℝ) ≤ k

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
  0 < (895222608673648123000394223/4168330000000000000000000000 : ℝ) ∧ 0 < (172270603519948893708844617/8336660000000000000000000000 : ℝ)

private theorem check51 : claim51 := by
  unfold claim51
  norm_num

def claim52 : Prop :=
  ∀ A B k d x y u v : ℝ, 0 ≤ A → 0 ≤ B →
    x ≤ (44774516795283/500000000000 : ℝ) → (24786471491497/250000000000 : ℝ) ≤ y → u ≤ (85784497967193/1000000000000 : ℝ) → (43353937376681/500000000000 : ℝ) ≤ v →
    RelayLaw.Gate (78951400000000000/186565880906193 : ℝ) (3976780000000000/186565880906193 : ℝ) (0 : ℝ) k (d+(A*x+B*u)) →
    RelayLaw.Gate (22444600000000000/62188626968731 : ℝ) (4359880000000000/186565880906193 : ℝ) (0 : ℝ) k (d+(A*y+B*v)) →
    (580880/416833 : ℝ) + A*(895222608673648123000394223/4168330000000000000000000000 : ℝ) + B*(172270603519948893708844617/8336660000000000000000000000 : ℝ) ≤ k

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
