-- Whole-circle cap and witnesses for the compiled contrasts only.
-- Exposure bounds, construction of the rows and physical projections are external.
import PhysicsCAS.Tone

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (12899584658285 : ℝ) (22088813261277 : ℝ) (1616089130000000 : ℝ) (621908578502 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (13143028797969 : ℝ) (16923720192759 : ℝ) (1462947230000000 : ℝ) (70054292120 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (24431096778211 : ℝ) (-345644872480 : ℝ) (1517467780000000 : ℝ) (154235723748 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (620657601967790000000/6808434281512658261 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro A t hA left right s19 s20 s22
  by_cases h0 : t ≤ (1/4 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s22 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  by_cases h1 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 h1 s20 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l1 := (lt_of_not_ge h1).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l1 right s19 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim1 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (23450453451281 : ℝ) (114683810002621 : ℝ) (7653326150000000 : ℝ) (10915928615794 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (48740579839068 : ℝ) (19387171426779 : ℝ) (4321816530000000 : ℝ) (1598032870906 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (1857444337150 : ℝ) (7308952266459 : ℝ) (513884270000000 : ℝ) (675667145741 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (28568236904630 : ℝ) (4616610193717 : ℝ) (2245984110000000 : ℝ) (74155721926 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (620657601967790000000/6808434281512658261 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro A t hA left right s0 s4 s8 s9
  by_cases h0 : t ≤ (1/4 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s9 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  by_cases h1 : t ≤ (399/1024 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 h1 s4 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l1 := (lt_of_not_ge h1).le
  by_cases h2 : t ≤ (25/64 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) l1 h2 s8 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l2 := (lt_of_not_ge h2).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l2 right s0 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim2 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (10680989445855 : ℝ) (9230200247749 : ℝ) (676551345000000 : ℝ) (356580717366 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (620657601967790000000/6808434281512658261 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro A t hA left right s6
  exact ToneLaw.arc hA (by norm_num) (by norm_num) left right s6 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim3 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (1034759308356 : ℝ) (-51945232210 : ℝ) (60026940000000 : ℝ) (7095000321 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (10496032912469 : ℝ) (17091939975742 : ℝ) (1495093420000000 : ℝ) (171427150059 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (345644872480 : ℝ) (24431096778211 : ℝ) (1517467780000000 : ℝ) (154235723748 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (620657601967790000000/6808434281512658261 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro A t hA left right s14 s21 s22
  by_cases h0 : t ≤ (1/4 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s14 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  by_cases h1 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 h1 s21 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l1 := (lt_of_not_ge h1).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l1 right s22 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim4 : Prop :=
  ∀ A x y : ℝ, 0 ≤ A → x^2+y^2=1 →
    ToneLaw.Seen A (-114683810002621 : ℝ) (23450453451281 : ℝ) (7653326150000000 : ℝ) (10915928615794 : ℝ) x y →
    ToneLaw.Seen A (-19387171426779 : ℝ) (48740579839068 : ℝ) (4321816530000000 : ℝ) (1598032870906 : ℝ) x y →
    ToneLaw.Seen A (-10680989445855 : ℝ) (-9230200247749 : ℝ) (676551345000000 : ℝ) (356580717366 : ℝ) x y →
    ToneLaw.Seen A (-7308952266459 : ℝ) (1857444337150 : ℝ) (513884270000000 : ℝ) (675667145741 : ℝ) x y →
    ToneLaw.Seen A (-4616610193717 : ℝ) (28568236904630 : ℝ) (2245984110000000 : ℝ) (74155721926 : ℝ) x y →
    ToneLaw.Seen A (-51945232210 : ℝ) (-1034759308356 : ℝ) (60026940000000 : ℝ) (7095000321 : ℝ) x y →
    ToneLaw.Seen A (12899584658285 : ℝ) (22088813261277 : ℝ) (1616089130000000 : ℝ) (621908578502 : ℝ) x y →
    ToneLaw.Seen A (13143028797969 : ℝ) (16923720192759 : ℝ) (1462947230000000 : ℝ) (70054292120 : ℝ) x y →
    ToneLaw.Seen A (17091939975742 : ℝ) (-10496032912469 : ℝ) (1495093420000000 : ℝ) (171427150059 : ℝ) x y →
    ToneLaw.Seen A (24431096778211 : ℝ) (-345644872480 : ℝ) (1517467780000000 : ℝ) (154235723748 : ℝ) x y →
    A / (8990909627454849/1000000000000000 : ℝ) ≤ (620657601967790000000000000000000000/61214017329545796805697729744357589 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro A x y hA hc s0 s4 s6 s8 s9 s14 s19 s20 s21 s22
  rw [div_le_iff₀ (show 0 < (8990909627454849/1000000000000000 : ℝ) by norm_num)]
  rw [show (620657601967790000000000000000000000/61214017329545796805697729744357589 : ℝ)*(8990909627454849/1000000000000000 : ℝ) = (620657601967790000000/6808434281512658261 : ℝ) by norm_num]
  rcases ToneLaw.circle hc with ⟨t,l,h,H|H|H|H⟩
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s19 s20 s22
    exact check0 A t hA l h s19 s20 s22
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s0 s4 s8 s9
    exact check1 A t hA l h (ToneLaw.rot1 s0) (ToneLaw.rot1 s4) (ToneLaw.rot1 s8) (ToneLaw.rot1 s9)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s6
    exact check2 A t hA l h (ToneLaw.rot2 s6)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s14 s21 s22
    exact check3 A t hA l h (ToneLaw.rot3 s14) (ToneLaw.rot3 s21) (ToneLaw.rot3 s22)

def claim5 : Prop :=
  (-817152/1207777 : ℝ)^2+(889375/1207777 : ℝ)^2=1

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  0 ≤ (28630425876691089973/2609895301576905000000 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (-114683810002621 : ℝ)*(-817152/1207777 : ℝ)+(23450453451281 : ℝ)*(889375/1207777 : ℝ) ≤ (7653326150000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(10915928615794 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (-65379669171465 : ℝ)*(-817152/1207777 : ℝ)+(139432992578547 : ℝ)*(889375/1207777 : ℝ) ≤ (12843433530000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(6036014328481 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  (-59598293024473 : ℝ)*(-817152/1207777 : ℝ)+(59243248188623 : ℝ)*(889375/1207777 : ℝ) ≤ (7142755250000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(5602928601007 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (-54924879428789 : ℝ)*(-817152/1207777 : ℝ)+(-12409142590264 : ℝ)*(889375/1207777 : ℝ) ≤ (4305004990000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(306302871835 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  (-19387171426779 : ℝ)*(-817152/1207777 : ℝ)+(48740579839068 : ℝ)*(889375/1207777 : ℝ) ≤ (4321816530000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(1598032870906 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  (-13515036280823 : ℝ)*(-817152/1207777 : ℝ)+(1463121558688 : ℝ)*(889375/1207777 : ℝ) ≤ (1019634400000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(568495718522 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (-10680989445855 : ℝ)*(-817152/1207777 : ℝ)+(-9230200247749 : ℝ)*(889375/1207777 : ℝ) ≤ (676551345000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(356580717366 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  (-10509797669795 : ℝ)*(-817152/1207777 : ℝ)+(8132659180147 : ℝ)*(889375/1207777 : ℝ) ≤ (1472929040000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(134325721468 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  (-7308952266459 : ℝ)*(-817152/1207777 : ℝ)+(1857444337150 : ℝ)*(889375/1207777 : ℝ) ≤ (513884270000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(675667145741 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  (-4616610193717 : ℝ)*(-817152/1207777 : ℝ)+(28568236904630 : ℝ)*(889375/1207777 : ℝ) ≤ (2245984110000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(74155721926 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  (-3779970733739 : ℝ)*(-817152/1207777 : ℝ)+(-2579348196906 : ℝ)*(889375/1207777 : ℝ) ≤ (662611210000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(33031431008 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  (-1363102665693 : ℝ)*(-817152/1207777 : ℝ)+(31046009032168 : ℝ)*(889375/1207777 : ℝ) ≤ (3893378590000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(895447152124 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  (-222268872529 : ℝ)*(-817152/1207777 : ℝ)+(-6508292297 : ℝ)*(889375/1207777 : ℝ) ≤ (310650700000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(7008572104 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  (-54667126648 : ℝ)*(-817152/1207777 : ℝ)+(-688406254281 : ℝ)*(889375/1207777 : ℝ) ≤ (39469910000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(18102857347 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  (-51945232210 : ℝ)*(-817152/1207777 : ℝ)+(-1034759308356 : ℝ)*(889375/1207777 : ℝ) ≤ (60026940000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(7095000321 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  (-46727244293 : ℝ)*(-817152/1207777 : ℝ)+(1203297270617 : ℝ)*(889375/1207777 : ℝ) ≤ (679182870000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(12838572874 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  (0 : ℝ)*(-817152/1207777 : ℝ)+(0 : ℝ)*(889375/1207777 : ℝ) ≤ (700710000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(1799285717 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  (46727244293 : ℝ)*(-817152/1207777 : ℝ)+(-1203297270617 : ℝ)*(889375/1207777 : ℝ) ≤ (725771790000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(12838572874 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  (222268872529 : ℝ)*(-817152/1207777 : ℝ)+(6508292297 : ℝ)*(889375/1207777 : ℝ) ≤ (169937720000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(7008572104 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  (12899584658285 : ℝ)*(-817152/1207777 : ℝ)+(22088813261277 : ℝ)*(889375/1207777 : ℝ) ≤ (1616089130000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(621908578502 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

def claim27 : Prop :=
  (13143028797969 : ℝ)*(-817152/1207777 : ℝ)+(16923720192759 : ℝ)*(889375/1207777 : ℝ) ≤ (1462947230000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(70054292120 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  norm_num

def claim28 : Prop :=
  (17091939975742 : ℝ)*(-817152/1207777 : ℝ)+(-10496032912469 : ℝ)*(889375/1207777 : ℝ) ≤ (1495093420000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(171427150059 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  (24431096778211 : ℝ)*(-817152/1207777 : ℝ)+(-345644872480 : ℝ)*(889375/1207777 : ℝ) ≤ (1517467780000000 : ℝ)*(28630425876691089973/2609895301576905000000 : ℝ)+(154235723748 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  norm_num

def claim30 : Prop :=
  (-10215424/18332225 : ℝ)^2+(15222207/18332225 : ℝ)^2=1

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  0 ≤ (1450506244999643734807/117724356622252125000000 : ℝ)

private theorem check31 : claim31 := by
  unfold claim31
  norm_num

def claim32 : Prop :=
  (-114683810002621 : ℝ)*(-10215424/18332225 : ℝ)+(23450453451281 : ℝ)*(15222207/18332225 : ℝ) ≤ (7653326150000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-10915928615794 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  norm_num

def claim33 : Prop :=
  (-65379669171465 : ℝ)*(-10215424/18332225 : ℝ)+(139432992578547 : ℝ)*(15222207/18332225 : ℝ) ≤ (12843433530000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-6036014328481 : ℝ)

private theorem check33 : claim33 := by
  unfold claim33
  norm_num

def claim34 : Prop :=
  (-59598293024473 : ℝ)*(-10215424/18332225 : ℝ)+(59243248188623 : ℝ)*(15222207/18332225 : ℝ) ≤ (7142755250000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-5602928601007 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  norm_num

def claim35 : Prop :=
  (-54924879428789 : ℝ)*(-10215424/18332225 : ℝ)+(-12409142590264 : ℝ)*(15222207/18332225 : ℝ) ≤ (4305004990000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-306302871835 : ℝ)

private theorem check35 : claim35 := by
  unfold claim35
  norm_num

def claim36 : Prop :=
  (-19387171426779 : ℝ)*(-10215424/18332225 : ℝ)+(48740579839068 : ℝ)*(15222207/18332225 : ℝ) ≤ (4321816530000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-1598032870906 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  norm_num

def claim37 : Prop :=
  (-13515036280823 : ℝ)*(-10215424/18332225 : ℝ)+(1463121558688 : ℝ)*(15222207/18332225 : ℝ) ≤ (1019634400000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-568495718522 : ℝ)

private theorem check37 : claim37 := by
  unfold claim37
  norm_num

def claim38 : Prop :=
  (-10680989445855 : ℝ)*(-10215424/18332225 : ℝ)+(-9230200247749 : ℝ)*(15222207/18332225 : ℝ) ≤ (676551345000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-356580717366 : ℝ)

private theorem check38 : claim38 := by
  unfold claim38
  norm_num

def claim39 : Prop :=
  (-10509797669795 : ℝ)*(-10215424/18332225 : ℝ)+(8132659180147 : ℝ)*(15222207/18332225 : ℝ) ≤ (1472929040000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-134325721468 : ℝ)

private theorem check39 : claim39 := by
  unfold claim39
  norm_num

def claim40 : Prop :=
  (-7308952266459 : ℝ)*(-10215424/18332225 : ℝ)+(1857444337150 : ℝ)*(15222207/18332225 : ℝ) ≤ (513884270000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-675667145741 : ℝ)

private theorem check40 : claim40 := by
  unfold claim40
  norm_num

def claim41 : Prop :=
  (-4616610193717 : ℝ)*(-10215424/18332225 : ℝ)+(28568236904630 : ℝ)*(15222207/18332225 : ℝ) ≤ (2245984110000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-74155721926 : ℝ)

private theorem check41 : claim41 := by
  unfold claim41
  norm_num

def claim42 : Prop :=
  (-3779970733739 : ℝ)*(-10215424/18332225 : ℝ)+(-2579348196906 : ℝ)*(15222207/18332225 : ℝ) ≤ (662611210000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-33031431008 : ℝ)

private theorem check42 : claim42 := by
  unfold claim42
  norm_num

def claim43 : Prop :=
  (-1363102665693 : ℝ)*(-10215424/18332225 : ℝ)+(31046009032168 : ℝ)*(15222207/18332225 : ℝ) ≤ (3893378590000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-895447152124 : ℝ)

private theorem check43 : claim43 := by
  unfold claim43
  norm_num

def claim44 : Prop :=
  (-222268872529 : ℝ)*(-10215424/18332225 : ℝ)+(-6508292297 : ℝ)*(15222207/18332225 : ℝ) ≤ (310650700000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-7008572104 : ℝ)

private theorem check44 : claim44 := by
  unfold claim44
  norm_num

def claim45 : Prop :=
  (-54667126648 : ℝ)*(-10215424/18332225 : ℝ)+(-688406254281 : ℝ)*(15222207/18332225 : ℝ) ≤ (39469910000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-18102857347 : ℝ)

private theorem check45 : claim45 := by
  unfold claim45
  norm_num

def claim46 : Prop :=
  (-51945232210 : ℝ)*(-10215424/18332225 : ℝ)+(-1034759308356 : ℝ)*(15222207/18332225 : ℝ) ≤ (60026940000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-7095000321 : ℝ)

private theorem check46 : claim46 := by
  unfold claim46
  norm_num

def claim47 : Prop :=
  (-46727244293 : ℝ)*(-10215424/18332225 : ℝ)+(1203297270617 : ℝ)*(15222207/18332225 : ℝ) ≤ (679182870000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-12838572874 : ℝ)

private theorem check47 : claim47 := by
  unfold claim47
  norm_num

def claim48 : Prop :=
  (0 : ℝ)*(-10215424/18332225 : ℝ)+(0 : ℝ)*(15222207/18332225 : ℝ) ≤ (700710000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-1799285717 : ℝ)

private theorem check48 : claim48 := by
  unfold claim48
  norm_num

def claim49 : Prop :=
  (46727244293 : ℝ)*(-10215424/18332225 : ℝ)+(-1203297270617 : ℝ)*(15222207/18332225 : ℝ) ≤ (725771790000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-12838572874 : ℝ)

private theorem check49 : claim49 := by
  unfold claim49
  norm_num

def claim50 : Prop :=
  (222268872529 : ℝ)*(-10215424/18332225 : ℝ)+(6508292297 : ℝ)*(15222207/18332225 : ℝ) ≤ (169937720000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-7008572104 : ℝ)

private theorem check50 : claim50 := by
  unfold claim50
  norm_num

def claim51 : Prop :=
  (12899584658285 : ℝ)*(-10215424/18332225 : ℝ)+(22088813261277 : ℝ)*(15222207/18332225 : ℝ) ≤ (1616089130000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-621908578502 : ℝ)

private theorem check51 : claim51 := by
  unfold claim51
  norm_num

def claim52 : Prop :=
  (13143028797969 : ℝ)*(-10215424/18332225 : ℝ)+(16923720192759 : ℝ)*(15222207/18332225 : ℝ) ≤ (1462947230000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-70054292120 : ℝ)

private theorem check52 : claim52 := by
  unfold claim52
  norm_num

def claim53 : Prop :=
  (17091939975742 : ℝ)*(-10215424/18332225 : ℝ)+(-10496032912469 : ℝ)*(15222207/18332225 : ℝ) ≤ (1495093420000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-171427150059 : ℝ)

private theorem check53 : claim53 := by
  unfold claim53
  norm_num

def claim54 : Prop :=
  (24431096778211 : ℝ)*(-10215424/18332225 : ℝ)+(-345644872480 : ℝ)*(15222207/18332225 : ℝ) ≤ (1517467780000000 : ℝ)*(1450506244999643734807/117724356622252125000000 : ℝ)+(-154235723748 : ℝ)

private theorem check54 : claim54 := by
  unfold claim54
  norm_num

theorem constraints : (((((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ ((claim9 ∧ claim10) ∧ (claim11 ∧ claim12)))) ∧ (((claim13 ∧ (claim14 ∧ claim15)) ∧ ((claim16 ∧ claim17) ∧ (claim18 ∧ claim19))) ∧ ((claim20 ∧ (claim21 ∧ claim22)) ∧ ((claim23 ∧ claim24) ∧ (claim25 ∧ claim26))))) ∧ ((((claim27 ∧ (claim28 ∧ claim29)) ∧ ((claim30 ∧ claim31) ∧ (claim32 ∧ claim33))) ∧ ((claim34 ∧ (claim35 ∧ claim36)) ∧ ((claim37 ∧ claim38) ∧ (claim39 ∧ claim40)))) ∧ (((claim41 ∧ (claim42 ∧ claim43)) ∧ ((claim44 ∧ claim45) ∧ (claim46 ∧ claim47))) ∧ ((claim48 ∧ (claim49 ∧ claim50)) ∧ ((claim51 ∧ claim52) ∧ (claim53 ∧ claim54)))))) :=
  ⟨⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨⟨check9, check10⟩, ⟨check11, check12⟩⟩⟩⟩, ⟨⟨⟨check13, ⟨check14, check15⟩⟩, ⟨⟨check16, check17⟩, ⟨check18, check19⟩⟩⟩, ⟨⟨check20, ⟨check21, check22⟩⟩, ⟨⟨check23, check24⟩, ⟨check25, check26⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check27, ⟨check28, check29⟩⟩, ⟨⟨check30, check31⟩, ⟨check32, check33⟩⟩⟩, ⟨⟨check34, ⟨check35, check36⟩⟩, ⟨⟨check37, check38⟩, ⟨check39, check40⟩⟩⟩⟩, ⟨⟨⟨check41, ⟨check42, check43⟩⟩, ⟨⟨check44, check45⟩, ⟨check46, check47⟩⟩⟩, ⟨⟨check48, ⟨check49, check50⟩⟩, ⟨⟨check51, check52⟩, ⟨check53, check54⟩⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms ToneLaw.quarter
#print axioms ToneLaw.circle
#print axioms ToneLaw.bernstein
#print axioms ToneLaw.arc
#print axioms ToneLaw.rot1
#print axioms ToneLaw.rot2
#print axioms ToneLaw.rot3
#print axioms ToneLaw.eliminate
#print axioms ToneLaw.combine
#print axioms ToneLaw.windows
#print axioms ToneLaw.projection
