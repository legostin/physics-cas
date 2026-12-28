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
  0 ≤ (1832671030142301/1019905000000000 : ℝ) ∧ (1832671030142301/1019905000000000 : ℝ) ≤ (3665342060381317/2039810000000000 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  ∀ k d : ℝ, (787398169010197/1000000000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-575588778254881/200000000000 : ℝ) + k*(83561/50 : ℝ) → (1832671030142301/1019905000000000 : ℝ) ≤ k

private theorem check6 : claim6 := by
  unfold claim6
  intro k d hl hh
  linarith only [hl,hh]

def claim7 : Prop :=
  ∀ k d : ℝ, (787398169010197/1000000000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-575588778254881/200000000000 : ℝ) + k*(83561/50 : ℝ) → (1832671030142301/1019905000000000 : ℝ) ≤ k

private theorem check7 : claim7 := by
  unfold claim7
  intro k d hl hh
  linarith only [hl,hh]

def claim8 : Prop :=
  0 ≤ (3627487267664487/2039810000000000 : ℝ) ∧ (3627487267664487/2039810000000000 : ℝ) ≤ (725497453599003/407962000000000 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  ∀ k d : ℝ, (135913666717159/200000000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-736979733519673/250000000000 : ℝ) + k*(83561/50 : ℝ) → (3627487267664487/2039810000000000 : ℝ) ≤ k

private theorem check9 : claim9 := by
  unfold claim9
  intro k d hl hh
  linarith only [hl,hh]

def claim10 : Prop :=
  ∀ k d : ℝ, (135913666717159/200000000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-736979733519673/250000000000 : ℝ) + k*(83561/50 : ℝ) → (3627487267664487/2039810000000000 : ℝ) ≤ k

private theorem check10 : claim10 := by
  unfold claim10
  intro k d hl hh
  linarith only [hl,hh]

def claim11 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (368100/203981 : ℝ) + (-17708065526197/1019905000000000 : ℝ) * c ≤ k → (369200/210663 : ℝ) + (901105872611/131664375000000 : ℝ) * c ≤ k → (9191394365936805200/5200902023953753739 : ℝ) ≤ k

private theorem check11 : claim11 := by
  unfold claim11
  intro c k hc h0 h1
  linarith only [hc,h0,h1]

def claim12 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (368100/203981 : ℝ) + (35416130833643/2039810000000000 : ℝ) * c ≤ k → (368100/203981 : ℝ) ≤ k

private theorem check12 : claim12 := by
  unfold claim12
  intro c k hc h0
  linarith only [hc,h0]

def claim13 : Prop :=
  0 ≤ (1835611378837783/1019905000000000 : ℝ) ∧ (1835611378837783/1019905000000000 : ℝ) ≤ (3671222757764627/2039810000000000 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  ∀ k d : ℝ, (794081209900981/1000000000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-575428309554917/200000000000 : ℝ) + k*(83561/50 : ℝ) → (1835611378837783/1019905000000000 : ℝ) ≤ k

private theorem check14 : claim14 := by
  unfold claim14
  intro k d hl hh
  linarith only [hl,hh]

def claim15 : Prop :=
  ∀ k d : ℝ, (794081209900981/1000000000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-575428309554917/200000000000 : ℝ) + k*(83561/50 : ℝ) → (1835611378837783/1019905000000000 : ℝ) ≤ k

private theorem check15 : claim15 := by
  unfold claim15
  intro k d hl hh
  linarith only [hl,hh]

def claim16 : Prop :=
  0 ≤ (3647585198244673/2039810000000000 : ℝ) ∧ (3647585198244673/2039810000000000 : ℝ) ≤ (911896299637261/509952500000000 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  ∀ k d : ℝ, (21950261293277/31250000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-2945176836859809/1000000000000 : ℝ) + k*(83561/50 : ℝ) → (3647585198244673/2039810000000000 : ℝ) ≤ k

private theorem check17 : claim17 := by
  unfold claim17
  intro k d hl hh
  linarith only [hl,hh]

def claim18 : Prop :=
  ∀ k d : ℝ, (21950261293277/31250000000 : ℝ) - k*(36859/100 : ℝ) ≤ d → d ≤ (-2945176836859809/1000000000000 : ℝ) + k*(83561/50 : ℝ) → (3647585198244673/2039810000000000 : ℝ) ≤ k

private theorem check18 : claim18 := by
  unfold claim18
  intro k d hl hh
  linarith only [hl,hh]

def claim19 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (368100/203981 : ℝ) + (-11057396496189/1019905000000000 : ℝ) * c ≤ k → (369200/210663 : ℝ) + (16704448812917/2106630000000000 : ℝ) * c ≤ k → (14313689180820705300/8066158809460949191 : ℝ) ≤ k

private theorem check19 : claim19 := by
  unfold claim19
  intro c k hc h0 h1
  linarith only [hc,h0,h1]

def claim20 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (368100/203981 : ℝ) + (22114792790939/2039810000000000 : ℝ) * c ≤ k → (368100/203981 : ℝ) ≤ k

private theorem check20 : claim20 := by
  unfold claim20
  intro c k hc h0
  linarith only [hc,h0]

def claim21 : Prop :=
  0 ≤ (580880/416833 : ℝ) ∧ (580880/416833 : ℝ) ≤ (580880/416833 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  ∀ k d : ℝ, (78951400000000000/186565880906193 : ℝ) - k*(3976780000000000/186565880906193 : ℝ) ≤ d → d ≤ (22444600000000000/62188626968731 : ℝ) + k*(4359880000000000/186565880906193 : ℝ) → (580880/416833 : ℝ) ≤ k

private theorem check22 : claim22 := by
  unfold claim22
  intro k d hl hh
  linarith only [hl,hh]

def claim23 : Prop :=
  ∀ k d : ℝ, (78951400000000000/186565880906193 : ℝ) - k*(3976780000000000/186565880906193 : ℝ) ≤ d → d ≤ (22444600000000000/62188626968731 : ℝ) + k*(4359880000000000/186565880906193 : ℝ) → (580880/416833 : ℝ) ≤ k

private theorem check23 : claim23 := by
  unfold claim23
  intro k d hl hh
  linarith only [hl,hh]

def claim24 : Prop :=
  0 ≤ (18505383173707261965888021797/9404700000000000000000000000 : ℝ) ∧ (18505383173707261965888021797/9404700000000000000000000000 : ℝ) ≤ (9252691602936822595283737753/4702350000000000000000000000 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  ∀ k d : ℝ, (35735841821641219980302841973/93282940453096500000000000 : ℝ) - k*(5044820000000000/186565880906193 : ℝ) ≤ d → d ≤ (17655433489858392664905887383/62188626968731000000000000 : ℝ) + k*(4359880000000000/186565880906193 : ℝ) → (18505383173707261965888021797/9404700000000000000000000000 : ℝ) ≤ k

private theorem check25 : claim25 := by
  unfold claim25
  intro k d hl hh
  linarith only [hl,hh]

def claim26 : Prop :=
  ∀ k d : ℝ, (35735841821641219980302841973/93282940453096500000000000 : ℝ) - k*(5044820000000000/186565880906193 : ℝ) ≤ d → d ≤ (17655433489858392664905887383/62188626968731000000000000 : ℝ) + k*(4359880000000000/186565880906193 : ℝ) → (18505383173707261965888021797/9404700000000000000000000000 : ℝ) ≤ k

private theorem check26 : claim26 := by
  unfold claim26
  intro k d hl hh
  linarith only [hl,hh]

def claim27 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (580880/416833 : ℝ) + (882744076836455207098539579/2084165000000000000000000000 : ℝ) * c ≤ k → (580880/416833 : ℝ) ≤ k

private theorem check27 : claim27 := by
  unfold claim27
  intro c k hc h0
  linarith only [hc,h0]

def claim28 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (580880/416833 : ℝ) + (-44137204392723821788778979/104208250000000000000000000 : ℝ) * c ≤ k → (627310/509641 : ℝ) + (8917665440109210846520641/37064800000000000000000000 : ℝ) * c ≤ k → (3901616383514289680/3024941158122007223 : ℝ) ≤ k

private theorem check28 : claim28 := by
  unfold claim28
  intro c k hc h0 h1
  linarith only [hc,h0,h1]

def claim29 : Prop :=
  0 ≤ (3719310201368121633860973499/1880940000000000000000000000 : ℝ) ∧ (3719310201368121633860973499/1880940000000000000000000000 : ℝ) ≤ (9298275517765821082231879/4702350000000000000000000 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  norm_num

def claim30 : Prop :=
  ∀ k d : ℝ, (36054895969688813657157230227/93282940453096500000000000 : ℝ) - k*(5044820000000000/186565880906193 : ℝ) ≤ d → d ≤ (17837746977512339715003197653/62188626968731000000000000 : ℝ) + k*(4359880000000000/186565880906193 : ℝ) → (3719310201368121633860973499/1880940000000000000000000000 : ℝ) ≤ k

private theorem check30 : claim30 := by
  unfold claim30
  intro k d hl hh
  linarith only [hl,hh]

def claim31 : Prop :=
  ∀ k d : ℝ, (36054895969688813657157230227/93282940453096500000000000 : ℝ) - k*(5044820000000000/186565880906193 : ℝ) ≤ d → d ≤ (17837746977512339715003197653/62188626968731000000000000 : ℝ) + k*(4359880000000000/186565880906193 : ℝ) → (3719310201368121633860973499/1880940000000000000000000000 : ℝ) ≤ k

private theorem check31 : claim31 := by
  unfold claim31
  intro k d hl hh
  linarith only [hl,hh]

def claim32 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (580880/416833 : ℝ) + (3567026814962372972506342929/8336660000000000000000000000 : ℝ) * c ≤ k → (580880/416833 : ℝ) ≤ k

private theorem check32 : claim32 := by
  unfold claim32
  intro c k hc h0
  linarith only [hc,h0]

def claim33 : Prop :=
  ∀ c k : ℝ, 0 ≤ c → (627310/509641 : ℝ) + (-1744742532449050599759840849/10192820000000000000000000000 : ℝ) * c ≤ k → (623810/593877 : ℝ) + (61029913181789097864577457/3959180000000000000000000000 : ℝ) * c ≤ k → (1612355187664575475/1513503558915461972 : ℝ) ≤ k

private theorem check33 : claim33 := by
  unfold claim33
  intro c k hc h0 h1
  linarith only [hc,h0,h1]

def claim34 : Prop :=
  |(30599516949800000000000/77766815835771146769 : ℝ)-(79857200000000000/186565880906193 : ℝ)| ≤ (580880/416833 : ℝ)*(11364560000000000/186565880906193 : ℝ)+(0 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  norm_num

def claim35 : Prop :=
  |(30599516949800000000000/77766815835771146769 : ℝ)-(80216600000000000/186565880906193 : ℝ)| ≤ (580880/416833 : ℝ)*(5044820000000000/186565880906193 : ℝ)+(0 : ℝ)

private theorem check35 : claim35 := by
  unfold claim35
  norm_num

def claim36 : Prop :=
  |(30599516949800000000000/77766815835771146769 : ℝ)-(77543600000000000/186565880906193 : ℝ)| ≤ (580880/416833 : ℝ)*(1891400000000000/62188626968731 : ℝ)+(0 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  norm_num

def claim37 : Prop :=
  |(30599516949800000000000/77766815835771146769 : ℝ)-(75233600000000000/186565880906193 : ℝ)| ≤ (580880/416833 : ℝ)*(1307760000000000/62188626968731 : ℝ)+(0 : ℝ)

private theorem check37 : claim37 := by
  unfold claim37
  norm_num

def claim38 : Prop :=
  |(30599516949800000000000/77766815835771146769 : ℝ)-(78951400000000000/186565880906193 : ℝ)| ≤ (580880/416833 : ℝ)*(3976780000000000/186565880906193 : ℝ)+(0 : ℝ)

private theorem check38 : claim38 := by
  unfold claim38
  norm_num

def claim39 : Prop :=
  |(30599516949800000000000/77766815835771146769 : ℝ)-(67403800000000000/186565880906193 : ℝ)| ≤ (580880/416833 : ℝ)*(6044600000000000/186565880906193 : ℝ)+(0 : ℝ)

private theorem check39 : claim39 := by
  unfold claim39
  norm_num

def claim40 : Prop :=
  |(30599516949800000000000/77766815835771146769 : ℝ)-(74955200000000000/186565880906193 : ℝ)| ≤ (580880/416833 : ℝ)*(6427180000000000/186565880906193 : ℝ)+(0 : ℝ)

private theorem check40 : claim40 := by
  unfold claim40
  norm_num

def claim41 : Prop :=
  |(30599516949800000000000/77766815835771146769 : ℝ)-(22444600000000000/62188626968731 : ℝ)| ≤ (580880/416833 : ℝ)*(4359880000000000/186565880906193 : ℝ)+(0 : ℝ)

private theorem check41 : claim41 := by
  unfold claim41
  norm_num

def claim42 : Prop :=
  |(30599516949800000000000/77766815835771146769 : ℝ)-(72518600000000000/186565880906193 : ℝ)| ≤ (580880/416833 : ℝ)*(5776180000000000/186565880906193 : ℝ)+(0 : ℝ)

private theorem check42 : claim42 := by
  unfold claim42
  norm_num

def claim43 : Prop :=
  |(30599516949800000000000/77766815835771146769 : ℝ)-(79880000000000000/186565880906193 : ℝ)| ≤ (580880/416833 : ℝ)*(5832940000000000/186565880906193 : ℝ)+(0 : ℝ)

private theorem check43 : claim43 := by
  unfold claim43
  norm_num

def claim44 : Prop :=
  |(30599516949800000000000/77766815835771146769 : ℝ)-(76240000000000000/186565880906193 : ℝ)| ≤ (580880/416833 : ℝ)*(1489160000000000/62188626968731 : ℝ)+(0 : ℝ)

private theorem check44 : claim44 := by
  unfold claim44
  norm_num

def claim45 : Prop :=
  0 < (882744076836455207098539579/2084165000000000000000000000 : ℝ) ∧ 0 < (3567026814962372972506342929/8336660000000000000000000000 : ℝ)

private theorem check45 : claim45 := by
  unfold claim45
  norm_num

def claim46 : Prop :=
  ∀ A B k d x y u v : ℝ, 0 ≤ A → 0 ≤ B →
    x ≤ (80698713375243/1000000000000 : ℝ) → (19924975312651/200000000000 : ℝ) ≤ y → u ≤ (7671297198889/100000000000 : ℝ) → (95832367226843/1000000000000 : ℝ) ≤ v →
    RelayLaw.Gate (78951400000000000/186565880906193 : ℝ) (3976780000000000/186565880906193 : ℝ) (0 : ℝ) k (d+(A*x+B*u)) →
    RelayLaw.Gate (22444600000000000/62188626968731 : ℝ) (4359880000000000/186565880906193 : ℝ) (0 : ℝ) k (d+(A*y+B*v)) →
    (580880/416833 : ℝ) + A*(882744076836455207098539579/2084165000000000000000000000 : ℝ) + B*(3567026814962372972506342929/8336660000000000000000000000 : ℝ) ≤ k

private theorem check46 : claim46 := by
  unfold claim46
  intro A B k d x y u v hA hB hx hy hu hv hr hs
  exact RelayLaw.mix (by norm_num) (by norm_num) hA hB
    (by linarith only [hx,hy]) (by linarith only [hu,hv]) hr hs

theorem constraints : (((((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) ∧ ((claim5 ∧ (claim6 ∧ claim7)) ∧ (claim8 ∧ (claim9 ∧ claim10)))) ∧ (((claim11 ∧ (claim12 ∧ claim13)) ∧ (claim14 ∧ (claim15 ∧ claim16))) ∧ ((claim17 ∧ (claim18 ∧ claim19)) ∧ (claim20 ∧ (claim21 ∧ claim22))))) ∧ ((((claim23 ∧ (claim24 ∧ claim25)) ∧ (claim26 ∧ (claim27 ∧ claim28))) ∧ ((claim29 ∧ (claim30 ∧ claim31)) ∧ (claim32 ∧ (claim33 ∧ claim34)))) ∧ (((claim35 ∧ (claim36 ∧ claim37)) ∧ (claim38 ∧ (claim39 ∧ claim40))) ∧ ((claim41 ∧ (claim42 ∧ claim43)) ∧ (claim44 ∧ (claim45 ∧ claim46)))))) :=
  ⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩, ⟨⟨check5, ⟨check6, check7⟩⟩, ⟨check8, ⟨check9, check10⟩⟩⟩⟩, ⟨⟨⟨check11, ⟨check12, check13⟩⟩, ⟨check14, ⟨check15, check16⟩⟩⟩, ⟨⟨check17, ⟨check18, check19⟩⟩, ⟨check20, ⟨check21, check22⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check23, ⟨check24, check25⟩⟩, ⟨check26, ⟨check27, check28⟩⟩⟩, ⟨⟨check29, ⟨check30, check31⟩⟩, ⟨check32, ⟨check33, check34⟩⟩⟩⟩, ⟨⟨⟨check35, ⟨check36, check37⟩⟩, ⟨check38, ⟨check39, check40⟩⟩⟩, ⟨⟨check41, ⟨check42, check43⟩⟩, ⟨check44, ⟨check45, check46⟩⟩⟩⟩⟩⟩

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
