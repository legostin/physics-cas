-- Whole-circle cap and witnesses for the compiled contrasts only.
-- Exposure bounds, construction of the rows and physical projections are external.
import PhysicsCAS.Tone

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (536516999951 : ℝ) (10261245186917 : ℝ) (345158200000000 : ℝ) (254131431985 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (1927557768973 : ℝ) (2109910267680 : ℝ) (127094600000000 : ℝ) (66188572355 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (19324283347524 : ℝ) (-3499252616225 : ℝ) (900062085000000 : ℝ) (2955385719816 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (23352779286983542500000/395968569491383774499 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro A t hA left right s17 s19 s25
  by_cases h0 : t ≤ (3/32 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s25 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  by_cases h1 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 h1 s19 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l1 := (lt_of_not_ge h1).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l1 right s17 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim1 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (788827975123 : ℝ) (627200694115 : ℝ) (29559070000000 : ℝ) (24388571732 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (23352779286983542500000/395968569491383774499 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro A t hA left right s10
  exact ToneLaw.arc hA (by norm_num) (by norm_num) left right s10 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim2 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (7878708212741 : ℝ) (288914575669 : ℝ) (275662220000000 : ℝ) (203028573967 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (2907869671085 : ℝ) (6051214539781 : ℝ) (336512615000000 : ℝ) (115751430509 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (23352779286983542500000/395968569491383774499 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro A t hA left right s6 s9
  by_cases h0 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s6 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s9 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim3 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (74324816758096 : ℝ) (-20529951000671 : ℝ) (3984976070000000 : ℝ) (1518000027600 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (3499252616225 : ℝ) (19324283347524 : ℝ) (900062085000000 : ℝ) (2955385719816 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (20453206308712 : ℝ) (20652429466123 : ℝ) (1379332890000000 : ℝ) (607200007820 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (23352779286983542500000/395968569491383774499 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro A t hA left right s3 s25 s27
  by_cases h0 : t ≤ (783/8192 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s3 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  by_cases h1 : t ≤ (3/4 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 h1 s27 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l1 := (lt_of_not_ge h1).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l1 right s25 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim4 : Prop :=
  ∀ A x y : ℝ, 0 ≤ A → x^2+y^2=1 →
    ToneLaw.Seen A (-20529951000671 : ℝ) (-74324816758096 : ℝ) (3984976070000000 : ℝ) (1518000027600 : ℝ) x y →
    ToneLaw.Seen A (-7878708212741 : ℝ) (-288914575669 : ℝ) (275662220000000 : ℝ) (203028573967 : ℝ) x y →
    ToneLaw.Seen A (-2907869671085 : ℝ) (-6051214539781 : ℝ) (336512615000000 : ℝ) (115751430509 : ℝ) x y →
    ToneLaw.Seen A (-627200694115 : ℝ) (788827975123 : ℝ) (29559070000000 : ℝ) (24388571732 : ℝ) x y →
    ToneLaw.Seen A (536516999951 : ℝ) (10261245186917 : ℝ) (345158200000000 : ℝ) (254131431985 : ℝ) x y →
    ToneLaw.Seen A (1927557768973 : ℝ) (2109910267680 : ℝ) (127094600000000 : ℝ) (66188572355 : ℝ) x y →
    ToneLaw.Seen A (19324283347524 : ℝ) (-3499252616225 : ℝ) (900062085000000 : ℝ) (2955385719816 : ℝ) x y →
    ToneLaw.Seen A (20652429466123 : ℝ) (-20453206308712 : ℝ) (1379332890000000 : ℝ) (607200007820 : ℝ) x y →
    A / (8990909627454849/1000000000000000 : ℝ) ≤ (7784259762327847500000000000000000000/1186705874536535593186414206773365217 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro A x y hA hc s3 s6 s9 s10 s17 s19 s25 s27
  rw [div_le_iff₀ (show 0 < (8990909627454849/1000000000000000 : ℝ) by norm_num)]
  rw [show (7784259762327847500000000000000000000/1186705874536535593186414206773365217 : ℝ)*(8990909627454849/1000000000000000 : ℝ) = (23352779286983542500000/395968569491383774499 : ℝ) by norm_num]
  rcases ToneLaw.circle hc with ⟨t,l,h,H|H|H|H⟩
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s17 s19 s25
    exact check0 A t hA l h s17 s19 s25
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s10
    exact check1 A t hA l h (ToneLaw.rot1 s10)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s6 s9
    exact check2 A t hA l h (ToneLaw.rot2 s6) (ToneLaw.rot2 s9)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s3 s25 s27
    exact check3 A t hA l h (ToneLaw.rot3 s3) (ToneLaw.rot3 s25) (ToneLaw.rot3 s27)

def claim5 : Prop :=
  (12828672/67721953 : ℝ)^2+(-66495775/67721953 : ℝ)^2=1

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  0 ≤ (143003511186742971959/8433448816208272187500 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (-46476755534435 : ℝ)*(12828672/67721953 : ℝ)+(-39048753141911 : ℝ)*(-66495775/67721953 : ℝ) ≤ (3462852530000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(1133377158302 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (-31819356835486 : ℝ)*(12828672/67721953 : ℝ)+(-24936535266585 : ℝ)*(-66495775/67721953 : ℝ) ≤ (2344360010000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(2370594295618 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  (-25770979679707 : ℝ)*(12828672/67721953 : ℝ)+(-36023341623624 : ℝ)*(-66495775/67721953 : ℝ) ≤ (1844489310000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(6330908584789 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (-20529951000671 : ℝ)*(12828672/67721953 : ℝ)+(-74324816758096 : ℝ)*(-66495775/67721953 : ℝ) ≤ (3984976070000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(1518000027600 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  (-9393052037067 : ℝ)*(12828672/67721953 : ℝ)+(-491193384431 : ℝ)*(-66495775/67721953 : ℝ) ≤ (582332860000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(192342859744 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  (-8586726043703 : ℝ)*(12828672/67721953 : ℝ)+(-11355353056224 : ℝ)*(-66495775/67721953 : ℝ) ≤ (1325819810000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(213651432850 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (-7878708212741 : ℝ)*(12828672/67721953 : ℝ)+(-288914575669 : ℝ)*(-66495775/67721953 : ℝ) ≤ (275662220000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(203028573967 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  (-6983470771635 : ℝ)*(12828672/67721953 : ℝ)+(243230239658 : ℝ)*(-66495775/67721953 : ℝ) ≤ (764241420000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(169148573837 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  (-3491250296101 : ℝ)*(12828672/67721953 : ℝ)+(7899918276333 : ℝ)*(-66495775/67721953 : ℝ) ≤ (428874600000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(179582859315 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  (-2907869671085 : ℝ)*(12828672/67721953 : ℝ)+(-6051214539781 : ℝ)*(-66495775/67721953 : ℝ) ≤ (336512615000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(115751430509 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  (-627200694115 : ℝ)*(12828672/67721953 : ℝ)+(788827975123 : ℝ)*(-66495775/67721953 : ℝ) ≤ (29559070000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(24388571732 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  (-582774537677 : ℝ)*(12828672/67721953 : ℝ)+(-3103309108909 : ℝ)*(-66495775/67721953 : ℝ) ≤ (246444320000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(492297143751 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  (-4765238090 : ℝ)*(12828672/67721953 : ℝ)+(-122812340199 : ℝ)*(-66495775/67721953 : ℝ) ≤ (38963220000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(6977142974 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  (0 : ℝ)*(12828672/67721953 : ℝ)+(0 : ℝ)*(-66495775/67721953 : ℝ) ≤ (11678500000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(119952381 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  (4765238090 : ℝ)*(12828672/67721953 : ℝ)+(122812340199 : ℝ)*(-66495775/67721953 : ℝ) ≤ (41616240000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(6977142974 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  (261433678419 : ℝ)*(12828672/67721953 : ℝ)+(-21026098771772 : ℝ)*(-66495775/67721953 : ℝ) ≤ (1587413710000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(405114292098 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  (364931188809 : ℝ)*(12828672/67721953 : ℝ)+(-1452325922254 : ℝ)*(-66495775/67721953 : ℝ) ≤ (172751310000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(30171429155 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  (536516999951 : ℝ)*(12828672/67721953 : ℝ)+(10261245186917 : ℝ)*(-66495775/67721953 : ℝ) ≤ (345158200000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(254131431985 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  (1207632382689 : ℝ)*(12828672/67721953 : ℝ)+(2575878043096 : ℝ)*(-66495775/67721953 : ℝ) ≤ (208337070000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(48337143798 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  (1927557768973 : ℝ)*(12828672/67721953 : ℝ)+(2109910267680 : ℝ)*(-66495775/67721953 : ℝ) ≤ (127094600000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(66188572355 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

def claim27 : Prop :=
  (2355284620315 : ℝ)*(12828672/67721953 : ℝ)+(-2527668666076 : ℝ)*(-66495775/67721953 : ℝ) ≤ (166824630000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(470862858134 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  norm_num

def claim28 : Prop :=
  (3934178067335 : ℝ)*(12828672/67721953 : ℝ)+(-43991140282704 : ℝ)*(-66495775/67721953 : ℝ) ≤ (2501532870000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(8851165731280 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  (6336137951457 : ℝ)*(12828672/67721953 : ℝ)+(1442679149395 : ℝ)*(-66495775/67721953 : ℝ) ≤ (379445200000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(145514287673 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  norm_num

def claim30 : Prop :=
  (6983470771635 : ℝ)*(12828672/67721953 : ℝ)+(-243230239658 : ℝ)*(-66495775/67721953 : ℝ) ≤ (1075382100000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(169148573837 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  (15615464846901 : ℝ)*(12828672/67721953 : ℝ)+(-11912676569529 : ℝ)*(-66495775/67721953 : ℝ) ≤ (1143629130000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(356274291086 : ℝ)

private theorem check31 : claim31 := by
  unfold claim31
  norm_num

def claim32 : Prop :=
  (19324283347524 : ℝ)*(12828672/67721953 : ℝ)+(-3499252616225 : ℝ)*(-66495775/67721953 : ℝ) ≤ (900062085000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(2955385719816 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  norm_num

def claim33 : Prop :=
  (20104080476063 : ℝ)*(12828672/67721953 : ℝ)+(-5867664578917 : ℝ)*(-66495775/67721953 : ℝ) ≤ (1177671390000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(388708576748 : ℝ)

private theorem check33 : claim33 := by
  unfold claim33
  norm_num

def claim34 : Prop :=
  (20652429466123 : ℝ)*(12828672/67721953 : ℝ)+(-20453206308712 : ℝ)*(-66495775/67721953 : ℝ) ≤ (1379332890000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(607200007820 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  norm_num

def claim35 : Prop :=
  (25218211406683 : ℝ)*(12828672/67721953 : ℝ)+(-32043093029248 : ℝ)*(-66495775/67721953 : ℝ) ≤ (2362755780000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(798411438854 : ℝ)

private theorem check35 : claim35 := by
  unfold claim35
  norm_num

def claim36 : Prop :=
  (36416199920494 : ℝ)*(12828672/67721953 : ℝ)+(-17105023970481 : ℝ)*(-66495775/67721953 : ℝ) ≤ (2065880570000000 : ℝ)*(143003511186742971959/8433448816208272187500 : ℝ)+(2473554296264 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  norm_num

def claim37 : Prop :=
  (1044480/4259329 : ℝ)^2+(-4129279/4259329 : ℝ)^2=1

private theorem check37 : claim37 := by
  unfold claim37
  norm_num

def claim38 : Prop :=
  0 ≤ (7885215158034541/375958192843000000 : ℝ)

private theorem check38 : claim38 := by
  unfold claim38
  norm_num

def claim39 : Prop :=
  (-46476755534435 : ℝ)*(1044480/4259329 : ℝ)+(-39048753141911 : ℝ)*(-4129279/4259329 : ℝ) ≤ (3462852530000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-1133377158302 : ℝ)

private theorem check39 : claim39 := by
  unfold claim39
  norm_num

def claim40 : Prop :=
  (-31819356835486 : ℝ)*(1044480/4259329 : ℝ)+(-24936535266585 : ℝ)*(-4129279/4259329 : ℝ) ≤ (2344360010000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-2370594295618 : ℝ)

private theorem check40 : claim40 := by
  unfold claim40
  norm_num

def claim41 : Prop :=
  (-25770979679707 : ℝ)*(1044480/4259329 : ℝ)+(-36023341623624 : ℝ)*(-4129279/4259329 : ℝ) ≤ (1844489310000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-6330908584789 : ℝ)

private theorem check41 : claim41 := by
  unfold claim41
  norm_num

def claim42 : Prop :=
  (-20529951000671 : ℝ)*(1044480/4259329 : ℝ)+(-74324816758096 : ℝ)*(-4129279/4259329 : ℝ) ≤ (3984976070000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-1518000027600 : ℝ)

private theorem check42 : claim42 := by
  unfold claim42
  norm_num

def claim43 : Prop :=
  (-9393052037067 : ℝ)*(1044480/4259329 : ℝ)+(-491193384431 : ℝ)*(-4129279/4259329 : ℝ) ≤ (582332860000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-192342859744 : ℝ)

private theorem check43 : claim43 := by
  unfold claim43
  norm_num

def claim44 : Prop :=
  (-8586726043703 : ℝ)*(1044480/4259329 : ℝ)+(-11355353056224 : ℝ)*(-4129279/4259329 : ℝ) ≤ (1325819810000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-213651432850 : ℝ)

private theorem check44 : claim44 := by
  unfold claim44
  norm_num

def claim45 : Prop :=
  (-7878708212741 : ℝ)*(1044480/4259329 : ℝ)+(-288914575669 : ℝ)*(-4129279/4259329 : ℝ) ≤ (275662220000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-203028573967 : ℝ)

private theorem check45 : claim45 := by
  unfold claim45
  norm_num

def claim46 : Prop :=
  (-6983470771635 : ℝ)*(1044480/4259329 : ℝ)+(243230239658 : ℝ)*(-4129279/4259329 : ℝ) ≤ (764241420000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-169148573837 : ℝ)

private theorem check46 : claim46 := by
  unfold claim46
  norm_num

def claim47 : Prop :=
  (-3491250296101 : ℝ)*(1044480/4259329 : ℝ)+(7899918276333 : ℝ)*(-4129279/4259329 : ℝ) ≤ (428874600000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-179582859315 : ℝ)

private theorem check47 : claim47 := by
  unfold claim47
  norm_num

def claim48 : Prop :=
  (-2907869671085 : ℝ)*(1044480/4259329 : ℝ)+(-6051214539781 : ℝ)*(-4129279/4259329 : ℝ) ≤ (336512615000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-115751430509 : ℝ)

private theorem check48 : claim48 := by
  unfold claim48
  norm_num

def claim49 : Prop :=
  (-627200694115 : ℝ)*(1044480/4259329 : ℝ)+(788827975123 : ℝ)*(-4129279/4259329 : ℝ) ≤ (29559070000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-24388571732 : ℝ)

private theorem check49 : claim49 := by
  unfold claim49
  norm_num

def claim50 : Prop :=
  (-582774537677 : ℝ)*(1044480/4259329 : ℝ)+(-3103309108909 : ℝ)*(-4129279/4259329 : ℝ) ≤ (246444320000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-492297143751 : ℝ)

private theorem check50 : claim50 := by
  unfold claim50
  norm_num

def claim51 : Prop :=
  (-4765238090 : ℝ)*(1044480/4259329 : ℝ)+(-122812340199 : ℝ)*(-4129279/4259329 : ℝ) ≤ (38963220000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-6977142974 : ℝ)

private theorem check51 : claim51 := by
  unfold claim51
  norm_num

def claim52 : Prop :=
  (0 : ℝ)*(1044480/4259329 : ℝ)+(0 : ℝ)*(-4129279/4259329 : ℝ) ≤ (11678500000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-119952381 : ℝ)

private theorem check52 : claim52 := by
  unfold claim52
  norm_num

def claim53 : Prop :=
  (4765238090 : ℝ)*(1044480/4259329 : ℝ)+(122812340199 : ℝ)*(-4129279/4259329 : ℝ) ≤ (41616240000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-6977142974 : ℝ)

private theorem check53 : claim53 := by
  unfold claim53
  norm_num

def claim54 : Prop :=
  (261433678419 : ℝ)*(1044480/4259329 : ℝ)+(-21026098771772 : ℝ)*(-4129279/4259329 : ℝ) ≤ (1587413710000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-405114292098 : ℝ)

private theorem check54 : claim54 := by
  unfold claim54
  norm_num

def claim55 : Prop :=
  (364931188809 : ℝ)*(1044480/4259329 : ℝ)+(-1452325922254 : ℝ)*(-4129279/4259329 : ℝ) ≤ (172751310000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-30171429155 : ℝ)

private theorem check55 : claim55 := by
  unfold claim55
  norm_num

def claim56 : Prop :=
  (536516999951 : ℝ)*(1044480/4259329 : ℝ)+(10261245186917 : ℝ)*(-4129279/4259329 : ℝ) ≤ (345158200000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-254131431985 : ℝ)

private theorem check56 : claim56 := by
  unfold claim56
  norm_num

def claim57 : Prop :=
  (1207632382689 : ℝ)*(1044480/4259329 : ℝ)+(2575878043096 : ℝ)*(-4129279/4259329 : ℝ) ≤ (208337070000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-48337143798 : ℝ)

private theorem check57 : claim57 := by
  unfold claim57
  norm_num

def claim58 : Prop :=
  (1927557768973 : ℝ)*(1044480/4259329 : ℝ)+(2109910267680 : ℝ)*(-4129279/4259329 : ℝ) ≤ (127094600000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-66188572355 : ℝ)

private theorem check58 : claim58 := by
  unfold claim58
  norm_num

def claim59 : Prop :=
  (2355284620315 : ℝ)*(1044480/4259329 : ℝ)+(-2527668666076 : ℝ)*(-4129279/4259329 : ℝ) ≤ (166824630000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-470862858134 : ℝ)

private theorem check59 : claim59 := by
  unfold claim59
  norm_num

def claim60 : Prop :=
  (3934178067335 : ℝ)*(1044480/4259329 : ℝ)+(-43991140282704 : ℝ)*(-4129279/4259329 : ℝ) ≤ (2501532870000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-8851165731280 : ℝ)

private theorem check60 : claim60 := by
  unfold claim60
  norm_num

def claim61 : Prop :=
  (6336137951457 : ℝ)*(1044480/4259329 : ℝ)+(1442679149395 : ℝ)*(-4129279/4259329 : ℝ) ≤ (379445200000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-145514287673 : ℝ)

private theorem check61 : claim61 := by
  unfold claim61
  norm_num

def claim62 : Prop :=
  (6983470771635 : ℝ)*(1044480/4259329 : ℝ)+(-243230239658 : ℝ)*(-4129279/4259329 : ℝ) ≤ (1075382100000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-169148573837 : ℝ)

private theorem check62 : claim62 := by
  unfold claim62
  norm_num

def claim63 : Prop :=
  (15615464846901 : ℝ)*(1044480/4259329 : ℝ)+(-11912676569529 : ℝ)*(-4129279/4259329 : ℝ) ≤ (1143629130000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-356274291086 : ℝ)

private theorem check63 : claim63 := by
  unfold claim63
  norm_num

def claim64 : Prop :=
  (19324283347524 : ℝ)*(1044480/4259329 : ℝ)+(-3499252616225 : ℝ)*(-4129279/4259329 : ℝ) ≤ (900062085000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-2955385719816 : ℝ)

private theorem check64 : claim64 := by
  unfold claim64
  norm_num

def claim65 : Prop :=
  (20104080476063 : ℝ)*(1044480/4259329 : ℝ)+(-5867664578917 : ℝ)*(-4129279/4259329 : ℝ) ≤ (1177671390000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-388708576748 : ℝ)

private theorem check65 : claim65 := by
  unfold claim65
  norm_num

def claim66 : Prop :=
  (20652429466123 : ℝ)*(1044480/4259329 : ℝ)+(-20453206308712 : ℝ)*(-4129279/4259329 : ℝ) ≤ (1379332890000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-607200007820 : ℝ)

private theorem check66 : claim66 := by
  unfold claim66
  norm_num

def claim67 : Prop :=
  (25218211406683 : ℝ)*(1044480/4259329 : ℝ)+(-32043093029248 : ℝ)*(-4129279/4259329 : ℝ) ≤ (2362755780000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-798411438854 : ℝ)

private theorem check67 : claim67 := by
  unfold claim67
  norm_num

def claim68 : Prop :=
  (36416199920494 : ℝ)*(1044480/4259329 : ℝ)+(-17105023970481 : ℝ)*(-4129279/4259329 : ℝ) ≤ (2065880570000000 : ℝ)*(7885215158034541/375958192843000000 : ℝ)+(-2473554296264 : ℝ)

private theorem check68 : claim68 := by
  unfold claim68
  norm_num

theorem constraints : ((((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ claim7))) ∧ (((claim8 ∧ claim9) ∧ (claim10 ∧ claim11)) ∧ ((claim12 ∧ claim13) ∧ (claim14 ∧ (claim15 ∧ claim16))))) ∧ ((((claim17 ∧ claim18) ∧ (claim19 ∧ claim20)) ∧ ((claim21 ∧ claim22) ∧ (claim23 ∧ claim24))) ∧ (((claim25 ∧ claim26) ∧ (claim27 ∧ claim28)) ∧ ((claim29 ∧ claim30) ∧ (claim31 ∧ (claim32 ∧ claim33)))))) ∧ (((((claim34 ∧ claim35) ∧ (claim36 ∧ claim37)) ∧ ((claim38 ∧ claim39) ∧ (claim40 ∧ claim41))) ∧ (((claim42 ∧ claim43) ∧ (claim44 ∧ claim45)) ∧ ((claim46 ∧ claim47) ∧ (claim48 ∧ (claim49 ∧ claim50))))) ∧ ((((claim51 ∧ claim52) ∧ (claim53 ∧ claim54)) ∧ ((claim55 ∧ claim56) ∧ (claim57 ∧ (claim58 ∧ claim59)))) ∧ (((claim60 ∧ claim61) ∧ (claim62 ∧ claim63)) ∧ ((claim64 ∧ claim65) ∧ (claim66 ∧ (claim67 ∧ claim68))))))) :=
  ⟨⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, check7⟩⟩⟩, ⟨⟨⟨check8, check9⟩, ⟨check10, check11⟩⟩, ⟨⟨check12, check13⟩, ⟨check14, ⟨check15, check16⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check17, check18⟩, ⟨check19, check20⟩⟩, ⟨⟨check21, check22⟩, ⟨check23, check24⟩⟩⟩, ⟨⟨⟨check25, check26⟩, ⟨check27, check28⟩⟩, ⟨⟨check29, check30⟩, ⟨check31, ⟨check32, check33⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check34, check35⟩, ⟨check36, check37⟩⟩, ⟨⟨check38, check39⟩, ⟨check40, check41⟩⟩⟩, ⟨⟨⟨check42, check43⟩, ⟨check44, check45⟩⟩, ⟨⟨check46, check47⟩, ⟨check48, ⟨check49, check50⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check51, check52⟩, ⟨check53, check54⟩⟩, ⟨⟨check55, check56⟩, ⟨check57, ⟨check58, check59⟩⟩⟩⟩, ⟨⟨⟨check60, check61⟩, ⟨check62, check63⟩⟩, ⟨⟨check64, check65⟩, ⟨check66, ⟨check67, check68⟩⟩⟩⟩⟩⟩⟩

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
