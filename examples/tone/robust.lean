-- Universal bound for at most one faulty index. Dependencies and contrasts are input.
import PhysicsCAS.Tone

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (4132224844517 : ℝ) (-78531369613 : ℝ) (212630910000000 : ℝ) (25850001587 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (8703299015110 : ℝ) (14766709777714 : ℝ) (970792010000000 : ℝ) (417717147589 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (7518510769289000000000/101387115386777479339 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro A t hA left right s16 s17
  by_cases h0 : t ≤ (1/4 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s16 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s17 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim1 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (-8809941224531 : ℝ) (25242524702264 : ℝ) (1250905650000000 : ℝ) (1452235722761 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (3179387338828 : ℝ) (4559138543378 : ℝ) (386026600000000 : ℝ) (243115717937 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (21440521164663 : ℝ) (3383067836240 : ℝ) (1558205360000000 : ℝ) (55746434315 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (941187644450 : ℝ) (576344089072 : ℝ) (78983540000000 : ℝ) (13470286389 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (7518510769289000000000/101387115386777479339 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro A t hA left right s1 s2 s4 s6
  by_cases h0 : t ≤ (3/16 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s4 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  by_cases h1 : t ≤ (1643/4096 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 h1 s6 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l1 := (lt_of_not_ge h1).le
  by_cases h2 : t ≤ (5/8 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) l1 h2 s2 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l2 := (lt_of_not_ge h2).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l2 right s1 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim2 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (25242524702264 : ℝ) (8809941224531 : ℝ) (1250905650000000 : ℝ) (1452235722761 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (54667126648 : ℝ) (688406254281 : ℝ) (39469910000000 : ℝ) (18102857347 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (7518510769289000000000/101387115386777479339 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro A t hA left right s1 s9
  by_cases h0 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s1 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s9 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim3 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (19958328063069 : ℝ) (22463959786227 : ℝ) (1170987590000000 : ℝ) (149301436132 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (7518510769289000000000/101387115386777479339 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro A t hA left right s20
  exact ToneLaw.arc hA (by norm_num) (by norm_num) left right s20 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim4 : Prop :=
  ∀ A x y : ℝ, 0 ≤ A → x^2+y^2=1 →
    ToneLaw.Seen A (-25242524702264 : ℝ) (-8809941224531 : ℝ) (1250905650000000 : ℝ) (1452235722761 : ℝ) x y →
    ToneLaw.Seen A (-4559138543378 : ℝ) (3179387338828 : ℝ) (386026600000000 : ℝ) (243115717937 : ℝ) x y →
    ToneLaw.Seen A (-3383067836240 : ℝ) (21440521164663 : ℝ) (1558205360000000 : ℝ) (55746434315 : ℝ) x y →
    ToneLaw.Seen A (-576344089072 : ℝ) (941187644450 : ℝ) (78983540000000 : ℝ) (13470286389 : ℝ) x y →
    ToneLaw.Seen A (-54667126648 : ℝ) (-688406254281 : ℝ) (39469910000000 : ℝ) (18102857347 : ℝ) x y →
    ToneLaw.Seen A (4132224844517 : ℝ) (-78531369613 : ℝ) (212630910000000 : ℝ) (25850001587 : ℝ) x y →
    ToneLaw.Seen A (8703299015110 : ℝ) (14766709777714 : ℝ) (970792010000000 : ℝ) (417717147589 : ℝ) x y →
    ToneLaw.Seen A (22463959786227 : ℝ) (-19958328063069 : ℝ) (1170987590000000 : ℝ) (149301436132 : ℝ) x y →
    A / (8990909627454849/1000000000000000 : ℝ) ≤ (7518510769289000000000000000000000000/911562391830853295542369046252864811 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro A x y hA hc s1 s2 s4 s6 s9 s16 s17 s20
  rw [div_le_iff₀ (show 0 < (8990909627454849/1000000000000000 : ℝ) by norm_num)]
  rw [show (7518510769289000000000000000000000000/911562391830853295542369046252864811 : ℝ)*(8990909627454849/1000000000000000 : ℝ) = (7518510769289000000000/101387115386777479339 : ℝ) by norm_num]
  rcases ToneLaw.circle hc with ⟨t,l,h,H|H|H|H⟩
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s16 s17
    exact check0 A t hA l h s16 s17
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s1 s2 s4 s6
    exact check1 A t hA l h (ToneLaw.rot1 s1) (ToneLaw.rot1 s2) (ToneLaw.rot1 s4) (ToneLaw.rot1 s6)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s1 s9
    exact check2 A t hA l h (ToneLaw.rot2 s1) (ToneLaw.rot2 s9)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s20
    exact check3 A t hA l h (ToneLaw.rot3 s20)

def claim5 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (4132224844517 : ℝ) (-78531369613 : ℝ) (212630910000000 : ℝ) (25850001587 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (8703299015110 : ℝ) (14766709777714 : ℝ) (970792010000000 : ℝ) (417717147589 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (13245933108589350000000/139556632946364729001 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  intro A t hA left right s18 s19
  by_cases h0 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s18 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s19 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim6 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (24402709220261 : ℝ) (115181155276308 : ℝ) (9129877640000000 : ℝ) (10795510041944 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (-25738133979193 : ℝ) (76022479140190 : ℝ) (4667338650000000 : ℝ) (4288350023935 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (16289211171712 : ℝ) (23074633236787 : ℝ) (2564790150000000 : ℝ) (1172820017223 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (4805766497978 : ℝ) (2913587377151 : ℝ) (495141270000000 : ℝ) (58598574651 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (10581061457563 : ℝ) (1982513158109 : ℝ) (781168460000000 : ℝ) (77263217273 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (13245933108589350000000/139556632946364729001 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  intro A t hA left right s0 s1 s5 s7 s9
  by_cases h0 : t ≤ (7/16 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s9 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  by_cases h1 : t ≤ (985/2048 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 h1 s7 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l1 := (lt_of_not_ge h1).le
  by_cases h2 : t ≤ (17/32 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) l1 h2 s5 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l2 := (lt_of_not_ge h2).le
  by_cases h3 : t ≤ (3/4 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) l2 h3 s0 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l3 := (lt_of_not_ge h3).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l3 right s1 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim7 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (76022479140190 : ℝ) (25738133979193 : ℝ) (4667338650000000 : ℝ) (4288350023935 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (54667126648 : ℝ) (688406254281 : ℝ) (39469910000000 : ℝ) (18102857347 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (13245933108589350000000/139556632946364729001 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  intro A t hA left right s1 s12
  by_cases h0 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s1 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s12 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim8 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (1034759308356 : ℝ) (-51945232210 : ℝ) (60026940000000 : ℝ) (7095000321 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (78531369613 : ℝ) (4132224844517 : ℝ) (212630910000000 : ℝ) (25850001587 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (10496032912469 : ℝ) (17091939975742 : ℝ) (1495093420000000 : ℝ) (171427150059 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (13245933108589350000000/139556632946364729001 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  intro A t hA left right s13 s18 s21
  by_cases h0 : t ≤ (1/4 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s13 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  by_cases h1 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 h1 s21 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l1 := (lt_of_not_ge h1).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l1 right s18 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim9 : Prop :=
  ∀ A x y : ℝ, 0 ≤ A → x^2+y^2=1 →
    ToneLaw.Seen A (-115181155276308 : ℝ) (24402709220261 : ℝ) (9129877640000000 : ℝ) (10795510041944 : ℝ) x y →
    ToneLaw.Seen A (-76022479140190 : ℝ) (-25738133979193 : ℝ) (4667338650000000 : ℝ) (4288350023935 : ℝ) x y →
    ToneLaw.Seen A (-23074633236787 : ℝ) (16289211171712 : ℝ) (2564790150000000 : ℝ) (1172820017223 : ℝ) x y →
    ToneLaw.Seen A (-2913587377151 : ℝ) (4805766497978 : ℝ) (495141270000000 : ℝ) (58598574651 : ℝ) x y →
    ToneLaw.Seen A (-1982513158109 : ℝ) (10581061457563 : ℝ) (781168460000000 : ℝ) (77263217273 : ℝ) x y →
    ToneLaw.Seen A (-54667126648 : ℝ) (-688406254281 : ℝ) (39469910000000 : ℝ) (18102857347 : ℝ) x y →
    ToneLaw.Seen A (-51945232210 : ℝ) (-1034759308356 : ℝ) (60026940000000 : ℝ) (7095000321 : ℝ) x y →
    ToneLaw.Seen A (4132224844517 : ℝ) (-78531369613 : ℝ) (212630910000000 : ℝ) (25850001587 : ℝ) x y →
    ToneLaw.Seen A (8703299015110 : ℝ) (14766709777714 : ℝ) (970792010000000 : ℝ) (417717147589 : ℝ) x y →
    ToneLaw.Seen A (17091939975742 : ℝ) (-10496032912469 : ℝ) (1495093420000000 : ℝ) (171427150059 : ℝ) x y →
    A / (8990909627454849/1000000000000000 : ℝ) ≤ (4415311036196450000000000000000000000/418247024910884403855786014416125283 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  intro A x y hA hc s0 s1 s5 s7 s9 s12 s13 s18 s19 s21
  rw [div_le_iff₀ (show 0 < (8990909627454849/1000000000000000 : ℝ) by norm_num)]
  rw [show (4415311036196450000000000000000000000/418247024910884403855786014416125283 : ℝ)*(8990909627454849/1000000000000000 : ℝ) = (13245933108589350000000/139556632946364729001 : ℝ) by norm_num]
  rcases ToneLaw.circle hc with ⟨t,l,h,H|H|H|H⟩
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s18 s19
    exact check5 A t hA l h s18 s19
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s0 s1 s5 s7 s9
    exact check6 A t hA l h (ToneLaw.rot1 s0) (ToneLaw.rot1 s1) (ToneLaw.rot1 s5) (ToneLaw.rot1 s7) (ToneLaw.rot1 s9)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s1 s12
    exact check7 A t hA l h (ToneLaw.rot2 s1) (ToneLaw.rot2 s12)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s13 s18 s21
    exact check8 A t hA l h (ToneLaw.rot3 s13) (ToneLaw.rot3 s18) (ToneLaw.rot3 s21)

def claim10 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (12899584658285 : ℝ) (22088813261277 : ℝ) (1616089130000000 : ℝ) (621908578502 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (13143028797969 : ℝ) (16923720192759 : ℝ) (1462947230000000 : ℝ) (70054292120 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (24431096778211 : ℝ) (-345644872480 : ℝ) (1517467780000000 : ℝ) (154235723748 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (620657601967790000000/6808434281512658261 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  intro A t hA left right s19 s20 s22
  by_cases h0 : t ≤ (1/4 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s22 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  by_cases h1 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 h1 s20 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l1 := (lt_of_not_ge h1).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l1 right s19 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim11 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (23450453451281 : ℝ) (114683810002621 : ℝ) (7653326150000000 : ℝ) (10915928615794 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (48740579839068 : ℝ) (19387171426779 : ℝ) (4321816530000000 : ℝ) (1598032870906 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (1857444337150 : ℝ) (7308952266459 : ℝ) (513884270000000 : ℝ) (675667145741 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (28568236904630 : ℝ) (4616610193717 : ℝ) (2245984110000000 : ℝ) (74155721926 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (620657601967790000000/6808434281512658261 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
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

def claim12 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (10680989445855 : ℝ) (9230200247749 : ℝ) (676551345000000 : ℝ) (356580717366 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (620657601967790000000/6808434281512658261 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  intro A t hA left right s6
  exact ToneLaw.arc hA (by norm_num) (by norm_num) left right s6 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim13 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (1034759308356 : ℝ) (-51945232210 : ℝ) (60026940000000 : ℝ) (7095000321 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (10496032912469 : ℝ) (17091939975742 : ℝ) (1495093420000000 : ℝ) (171427150059 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (345644872480 : ℝ) (24431096778211 : ℝ) (1517467780000000 : ℝ) (154235723748 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (620657601967790000000/6808434281512658261 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  intro A t hA left right s14 s21 s22
  by_cases h0 : t ≤ (1/4 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s14 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  by_cases h1 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 h1 s21 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l1 := (lt_of_not_ge h1).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l1 right s22 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim14 : Prop :=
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

private theorem check14 : claim14 := by
  unfold claim14
  intro A x y hA hc s0 s4 s6 s8 s9 s14 s19 s20 s21 s22
  rw [div_le_iff₀ (show 0 < (8990909627454849/1000000000000000 : ℝ) by norm_num)]
  rw [show (620657601967790000000000000000000000/61214017329545796805697729744357589 : ℝ)*(8990909627454849/1000000000000000 : ℝ) = (620657601967790000000/6808434281512658261 : ℝ) by norm_num]
  rcases ToneLaw.circle hc with ⟨t,l,h,H|H|H|H⟩
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s19 s20 s22
    exact check10 A t hA l h s19 s20 s22
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s0 s4 s8 s9
    exact check11 A t hA l h (ToneLaw.rot1 s0) (ToneLaw.rot1 s4) (ToneLaw.rot1 s8) (ToneLaw.rot1 s9)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s6
    exact check12 A t hA l h (ToneLaw.rot2 s6)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s14 s21 s22
    exact check13 A t hA l h (ToneLaw.rot3 s14) (ToneLaw.rot3 s21) (ToneLaw.rot3 s22)

def claim15 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (10742330869571 : ℝ) (75783879520078 : ℝ) (5722891120000000 : ℝ) (256032875272 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (34044920288734 : ℝ) (6150770050179 : ℝ) (1460299320000000 : ℝ) (182427154405 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (115547642712490281250000/1306556379157933268957 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  intro A t hA left right s15 s16
  by_cases h0 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s16 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s15 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim16 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (-24241863999367 : ℝ) (59721111144669 : ℝ) (4424599700000000 : ℝ) (309194303927 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (1879467281258 : ℝ) (1996927916520 : ℝ) (213479520000000 : ℝ) (35630573173 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (1881626908948 : ℝ) (1150138274464 : ℝ) (163055920000000 : ℝ) (26918572777 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (115547642712490281250000/1306556379157933268957 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  intro A t hA left right s0 s5 s7
  by_cases h0 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s7 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  by_cases h1 : t ≤ (12223/16384 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 h1 s5 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l1 := (lt_of_not_ge h1).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l1 right s0 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim17 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (59721111144669 : ℝ) (24241863999367 : ℝ) (4424599700000000 : ℝ) (309194303927 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (4056665642644 : ℝ) (7292680693817 : ℝ) (448177880000000 : ℝ) (40574288001 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (115547642712490281250000/1306556379157933268957 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  intro A t hA left right s0 s2
  by_cases h0 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s0 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s2 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim18 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (35260911208517 : ℝ) (-1454379117594 : ℝ) (2246254100000000 : ℝ) (203374297551 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (-6150770050179 : ℝ) (34044920288734 : ℝ) (1460299320000000 : ℝ) (182427154405 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (115547642712490281250000/1306556379157933268957 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  intro A t hA left right s6 s16
  by_cases h0 : t ≤ (3/8 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s6 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s16 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim19 : Prop :=
  ∀ A x y : ℝ, 0 ≤ A → x^2+y^2=1 →
    ToneLaw.Seen A (-59721111144669 : ℝ) (-24241863999367 : ℝ) (4424599700000000 : ℝ) (309194303927 : ℝ) x y →
    ToneLaw.Seen A (-4056665642644 : ℝ) (-7292680693817 : ℝ) (448177880000000 : ℝ) (40574288001 : ℝ) x y →
    ToneLaw.Seen A (-1996927916520 : ℝ) (1879467281258 : ℝ) (213479520000000 : ℝ) (35630573173 : ℝ) x y →
    ToneLaw.Seen A (-1454379117594 : ℝ) (-35260911208517 : ℝ) (2246254100000000 : ℝ) (203374297551 : ℝ) x y →
    ToneLaw.Seen A (-1150138274464 : ℝ) (1881626908948 : ℝ) (163055920000000 : ℝ) (26918572777 : ℝ) x y →
    ToneLaw.Seen A (10742330869571 : ℝ) (75783879520078 : ℝ) (5722891120000000 : ℝ) (256032875272 : ℝ) x y →
    ToneLaw.Seen A (34044920288734 : ℝ) (6150770050179 : ℝ) (1460299320000000 : ℝ) (182427154405 : ℝ) x y →
    A / (8990909627454849/1000000000000000 : ℝ) ≤ (115547642712490281250000000000000000000/11747130328183610243792678338490822493 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  intro A x y hA hc s0 s2 s5 s6 s7 s15 s16
  rw [div_le_iff₀ (show 0 < (8990909627454849/1000000000000000 : ℝ) by norm_num)]
  rw [show (115547642712490281250000000000000000000/11747130328183610243792678338490822493 : ℝ)*(8990909627454849/1000000000000000 : ℝ) = (115547642712490281250000/1306556379157933268957 : ℝ) by norm_num]
  rcases ToneLaw.circle hc with ⟨t,l,h,H|H|H|H⟩
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s15 s16
    exact check15 A t hA l h s15 s16
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s0 s5 s7
    exact check16 A t hA l h (ToneLaw.rot1 s0) (ToneLaw.rot1 s5) (ToneLaw.rot1 s7)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s0 s2
    exact check17 A t hA l h (ToneLaw.rot2 s0) (ToneLaw.rot2 s2)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s6 s16
    exact check18 A t hA l h (ToneLaw.rot3 s6) (ToneLaw.rot3 s16)

def claim20 : Prop :=
  ∀ (bad : ℕ) (A x y : ℝ), 0 ≤ A → x^2+y^2=1 →
    (bad ∉ [0, 9, 11, 35, 61, 62, 74, 75, 78, 79, 80, 86, 91, 93] → (ToneLaw.Seen A (-25242524702264 : ℝ) (-8809941224531 : ℝ) (1250905650000000 : ℝ) (1452235722761 : ℝ) x y ∧
      ToneLaw.Seen A (-4559138543378 : ℝ) (3179387338828 : ℝ) (386026600000000 : ℝ) (243115717937 : ℝ) x y ∧
      ToneLaw.Seen A (-3383067836240 : ℝ) (21440521164663 : ℝ) (1558205360000000 : ℝ) (55746434315 : ℝ) x y ∧
      ToneLaw.Seen A (-576344089072 : ℝ) (941187644450 : ℝ) (78983540000000 : ℝ) (13470286389 : ℝ) x y ∧
      ToneLaw.Seen A (-54667126648 : ℝ) (-688406254281 : ℝ) (39469910000000 : ℝ) (18102857347 : ℝ) x y ∧
      ToneLaw.Seen A (4132224844517 : ℝ) (-78531369613 : ℝ) (212630910000000 : ℝ) (25850001587 : ℝ) x y ∧
      ToneLaw.Seen A (8703299015110 : ℝ) (14766709777714 : ℝ) (970792010000000 : ℝ) (417717147589 : ℝ) x y ∧
      ToneLaw.Seen A (22463959786227 : ℝ) (-19958328063069 : ℝ) (1170987590000000 : ℝ) (149301436132 : ℝ) x y)) →
    (bad ∉ [0, 3, 8, 11, 33, 35, 61, 62, 74, 75, 78, 79, 86, 87, 92] → (ToneLaw.Seen A (-115181155276308 : ℝ) (24402709220261 : ℝ) (9129877640000000 : ℝ) (10795510041944 : ℝ) x y ∧
      ToneLaw.Seen A (-76022479140190 : ℝ) (-25738133979193 : ℝ) (4667338650000000 : ℝ) (4288350023935 : ℝ) x y ∧
      ToneLaw.Seen A (-23074633236787 : ℝ) (16289211171712 : ℝ) (2564790150000000 : ℝ) (1172820017223 : ℝ) x y ∧
      ToneLaw.Seen A (-2913587377151 : ℝ) (4805766497978 : ℝ) (495141270000000 : ℝ) (58598574651 : ℝ) x y ∧
      ToneLaw.Seen A (-1982513158109 : ℝ) (10581061457563 : ℝ) (781168460000000 : ℝ) (77263217273 : ℝ) x y ∧
      ToneLaw.Seen A (-54667126648 : ℝ) (-688406254281 : ℝ) (39469910000000 : ℝ) (18102857347 : ℝ) x y ∧
      ToneLaw.Seen A (-51945232210 : ℝ) (-1034759308356 : ℝ) (60026940000000 : ℝ) (7095000321 : ℝ) x y ∧
      ToneLaw.Seen A (4132224844517 : ℝ) (-78531369613 : ℝ) (212630910000000 : ℝ) (25850001587 : ℝ) x y ∧
      ToneLaw.Seen A (8703299015110 : ℝ) (14766709777714 : ℝ) (970792010000000 : ℝ) (417717147589 : ℝ) x y ∧
      ToneLaw.Seen A (17091939975742 : ℝ) (-10496032912469 : ℝ) (1495093420000000 : ℝ) (171427150059 : ℝ) x y)) →
    (bad ∉ [0, 3, 9, 14, 33, 35, 61, 62, 74, 75, 78, 79, 83, 86, 87, 91, 92] → (ToneLaw.Seen A (-114683810002621 : ℝ) (23450453451281 : ℝ) (7653326150000000 : ℝ) (10915928615794 : ℝ) x y ∧
      ToneLaw.Seen A (-19387171426779 : ℝ) (48740579839068 : ℝ) (4321816530000000 : ℝ) (1598032870906 : ℝ) x y ∧
      ToneLaw.Seen A (-10680989445855 : ℝ) (-9230200247749 : ℝ) (676551345000000 : ℝ) (356580717366 : ℝ) x y ∧
      ToneLaw.Seen A (-7308952266459 : ℝ) (1857444337150 : ℝ) (513884270000000 : ℝ) (675667145741 : ℝ) x y ∧
      ToneLaw.Seen A (-4616610193717 : ℝ) (28568236904630 : ℝ) (2245984110000000 : ℝ) (74155721926 : ℝ) x y ∧
      ToneLaw.Seen A (-51945232210 : ℝ) (-1034759308356 : ℝ) (60026940000000 : ℝ) (7095000321 : ℝ) x y ∧
      ToneLaw.Seen A (12899584658285 : ℝ) (22088813261277 : ℝ) (1616089130000000 : ℝ) (621908578502 : ℝ) x y ∧
      ToneLaw.Seen A (13143028797969 : ℝ) (16923720192759 : ℝ) (1462947230000000 : ℝ) (70054292120 : ℝ) x y ∧
      ToneLaw.Seen A (17091939975742 : ℝ) (-10496032912469 : ℝ) (1495093420000000 : ℝ) (171427150059 : ℝ) x y ∧
      ToneLaw.Seen A (24431096778211 : ℝ) (-345644872480 : ℝ) (1517467780000000 : ℝ) (154235723748 : ℝ) x y)) →
    (bad ∉ [9, 11, 33, 37, 60, 64, 73, 77, 80, 87, 88] → (ToneLaw.Seen A (-59721111144669 : ℝ) (-24241863999367 : ℝ) (4424599700000000 : ℝ) (309194303927 : ℝ) x y ∧
      ToneLaw.Seen A (-4056665642644 : ℝ) (-7292680693817 : ℝ) (448177880000000 : ℝ) (40574288001 : ℝ) x y ∧
      ToneLaw.Seen A (-1996927916520 : ℝ) (1879467281258 : ℝ) (213479520000000 : ℝ) (35630573173 : ℝ) x y ∧
      ToneLaw.Seen A (-1454379117594 : ℝ) (-35260911208517 : ℝ) (2246254100000000 : ℝ) (203374297551 : ℝ) x y ∧
      ToneLaw.Seen A (-1150138274464 : ℝ) (1881626908948 : ℝ) (163055920000000 : ℝ) (26918572777 : ℝ) x y ∧
      ToneLaw.Seen A (10742330869571 : ℝ) (75783879520078 : ℝ) (5722891120000000 : ℝ) (256032875272 : ℝ) x y ∧
      ToneLaw.Seen A (34044920288734 : ℝ) (6150770050179 : ℝ) (1460299320000000 : ℝ) (182427154405 : ℝ) x y)) →
    A / (8990909627454849/1000000000000000 : ℝ) ≤ (4415311036196450000000000000000000000/418247024910884403855786014416125283 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  intro bad A x y hA circle h0 h1 h2 h3
  have available : bad ∉ [0, 9, 11, 35, 61, 62, 74, 75, 78, 79, 80, 86, 91, 93] ∨ bad ∉ [0, 3, 8, 11, 33, 35, 61, 62, 74, 75, 78, 79, 86, 87, 92] ∨ bad ∉ [0, 3, 9, 14, 33, 35, 61, 62, 74, 75, 78, 79, 83, 86, 87, 91, 92] ∨ bad ∉ [9, 11, 33, 37, 60, 64, 73, 77, 80, 87, 88] := by
    by_cases hb : bad ∈ [0, 9, 11, 35, 61, 62, 74, 75, 78, 79, 80, 86, 91, 93]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · exact Or.inl hb
  rcases available with free | free | free | free
  · obtain ⟨p1, p2, p4, p6, p9, p16, p17, p20⟩ := h0 free
    exact le_trans (check4 A x y hA circle p1 p2 p4 p6 p9 p16 p17 p20) (by norm_num)
  · obtain ⟨p0, p1, p5, p7, p9, p12, p13, p18, p19, p21⟩ := h1 free
    exact le_trans (check9 A x y hA circle p0 p1 p5 p7 p9 p12 p13 p18 p19 p21) (by norm_num)
  · obtain ⟨p0, p4, p6, p8, p9, p14, p19, p20, p21, p22⟩ := h2 free
    exact le_trans (check14 A x y hA circle p0 p4 p6 p8 p9 p14 p19 p20 p21 p22) (by norm_num)
  · obtain ⟨p0, p2, p5, p6, p7, p15, p16⟩ := h3 free
    exact le_trans (check19 A x y hA circle p0 p2 p5 p6 p7 p15 p16) (by norm_num)

theorem constraints : ((((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) ∧ ((claim5 ∧ claim6) ∧ (claim7 ∧ (claim8 ∧ claim9)))) ∧ (((claim10 ∧ claim11) ∧ (claim12 ∧ (claim13 ∧ claim14))) ∧ ((claim15 ∧ (claim16 ∧ claim17)) ∧ (claim18 ∧ (claim19 ∧ claim20))))) :=
  ⟨⟨⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩, ⟨⟨check5, check6⟩, ⟨check7, ⟨check8, check9⟩⟩⟩⟩, ⟨⟨⟨check10, check11⟩, ⟨check12, ⟨check13, check14⟩⟩⟩, ⟨⟨check15, ⟨check16, check17⟩⟩, ⟨check18, ⟨check19, check20⟩⟩⟩⟩⟩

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
