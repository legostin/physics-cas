-- Whole-circle cap and witnesses for the compiled contrasts only.
-- Exposure bounds, construction of the rows and physical projections are external.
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
  (-13459456/19476665 : ℝ)^2+(14077767/19476665 : ℝ)^2=1

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  0 ≤ (20744742014117995297/1538335949094100000000 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (-60115216327463 : ℝ)*(-13459456/19476665 : ℝ)+(-23813290990121 : ℝ)*(14077767/19476665 : ℝ) ≤ (4148452400000000 : ℝ)*(20744742014117995297/1538335949094100000000 : ℝ)+(364980015713 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (-25242524702264 : ℝ)*(-13459456/19476665 : ℝ)+(-8809941224531 : ℝ)*(14077767/19476665 : ℝ) ≤ (1250905650000000 : ℝ)*(20744742014117995297/1538335949094100000000 : ℝ)+(1452235722761 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  (-4559138543378 : ℝ)*(-13459456/19476665 : ℝ)+(3179387338828 : ℝ)*(14077767/19476665 : ℝ) ≤ (386026600000000 : ℝ)*(20744742014117995297/1538335949094100000000 : ℝ)+(243115717937 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (-3779970733739 : ℝ)*(-13459456/19476665 : ℝ)+(-2579348196906 : ℝ)*(14077767/19476665 : ℝ) ≤ (662611210000000 : ℝ)*(20744742014117995297/1538335949094100000000 : ℝ)+(33031431008 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  (-3383067836240 : ℝ)*(-13459456/19476665 : ℝ)+(21440521164663 : ℝ)*(14077767/19476665 : ℝ) ≤ (1558205360000000 : ℝ)*(20744742014117995297/1538335949094100000000 : ℝ)+(55746434315 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  (-1363102665693 : ℝ)*(-13459456/19476665 : ℝ)+(31046009032168 : ℝ)*(14077767/19476665 : ℝ) ≤ (3893378590000000 : ℝ)*(20744742014117995297/1538335949094100000000 : ℝ)+(895447152124 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (-576344089072 : ℝ)*(-13459456/19476665 : ℝ)+(941187644450 : ℝ)*(14077767/19476665 : ℝ) ≤ (78983540000000 : ℝ)*(20744742014117995297/1538335949094100000000 : ℝ)+(13470286389 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  (-511709835655 : ℝ)*(-13459456/19476665 : ℝ)+(399645832003 : ℝ)*(14077767/19476665 : ℝ) ≤ (62658640000000 : ℝ)*(20744742014117995297/1538335949094100000000 : ℝ)+(6681714642 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  (-222268872529 : ℝ)*(-13459456/19476665 : ℝ)+(-6508292297 : ℝ)*(14077767/19476665 : ℝ) ≤ (310650700000000 : ℝ)*(20744742014117995297/1538335949094100000000 : ℝ)+(7008572104 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  (-54667126648 : ℝ)*(-13459456/19476665 : ℝ)+(-688406254281 : ℝ)*(14077767/19476665 : ℝ) ≤ (39469910000000 : ℝ)*(20744742014117995297/1538335949094100000000 : ℝ)+(18102857347 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  (-51945232210 : ℝ)*(-13459456/19476665 : ℝ)+(-1034759308356 : ℝ)*(14077767/19476665 : ℝ) ≤ (60026940000000 : ℝ)*(20744742014117995297/1538335949094100000000 : ℝ)+(7095000321 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  (-46727244293 : ℝ)*(-13459456/19476665 : ℝ)+(1203297270617 : ℝ)*(14077767/19476665 : ℝ) ≤ (679182870000000 : ℝ)*(20744742014117995297/1538335949094100000000 : ℝ)+(12838572874 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  (0 : ℝ)*(-13459456/19476665 : ℝ)+(0 : ℝ)*(14077767/19476665 : ℝ) ≤ (700710000000 : ℝ)*(20744742014117995297/1538335949094100000000 : ℝ)+(1799285717 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  (46727244293 : ℝ)*(-13459456/19476665 : ℝ)+(-1203297270617 : ℝ)*(14077767/19476665 : ℝ) ≤ (725771790000000 : ℝ)*(20744742014117995297/1538335949094100000000 : ℝ)+(12838572874 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  (222268872529 : ℝ)*(-13459456/19476665 : ℝ)+(6508292297 : ℝ)*(14077767/19476665 : ℝ) ≤ (169937720000000 : ℝ)*(20744742014117995297/1538335949094100000000 : ℝ)+(7008572104 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  (3304029887165 : ℝ)*(-13459456/19476665 : ℝ)+(18142954990389 : ℝ)*(14077767/19476665 : ℝ) ≤ (1220576060000000 : ℝ)*(20744742014117995297/1538335949094100000000 : ℝ)+(496485004424 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  (4132224844517 : ℝ)*(-13459456/19476665 : ℝ)+(-78531369613 : ℝ)*(14077767/19476665 : ℝ) ≤ (212630910000000 : ℝ)*(20744742014117995297/1538335949094100000000 : ℝ)+(25850001587 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  (8703299015110 : ℝ)*(-13459456/19476665 : ℝ)+(14766709777714 : ℝ)*(14077767/19476665 : ℝ) ≤ (970792010000000 : ℝ)*(20744742014117995297/1538335949094100000000 : ℝ)+(417717147589 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  (8859105113411 : ℝ)*(-13459456/19476665 : ℝ)+(11313776255822 : ℝ)*(14077767/19476665 : ℝ) ≤ (894861790000000 : ℝ)*(20744742014117995297/1538335949094100000000 : ℝ)+(46875718574 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  (17091939975742 : ℝ)*(-13459456/19476665 : ℝ)+(-10496032912469 : ℝ)*(14077767/19476665 : ℝ) ≤ (1495093420000000 : ℝ)*(20744742014117995297/1538335949094100000000 : ℝ)+(171427150059 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

def claim27 : Prop :=
  (22463959786227 : ℝ)*(-13459456/19476665 : ℝ)+(-19958328063069 : ℝ)*(14077767/19476665 : ℝ) ≤ (1170987590000000 : ℝ)*(20744742014117995297/1538335949094100000000 : ℝ)+(149301436132 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  norm_num

def claim28 : Prop :=
  (-1355776/4303865 : ℝ)^2+(4084743/4303865 : ℝ)^2=1

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  0 ≤ (23101406512494571581/1676576377929100000000 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  norm_num

def claim30 : Prop :=
  (-60115216327463 : ℝ)*(-1355776/4303865 : ℝ)+(-23813290990121 : ℝ)*(4084743/4303865 : ℝ) ≤ (4148452400000000 : ℝ)*(23101406512494571581/1676576377929100000000 : ℝ)+(-364980015713 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  (-25242524702264 : ℝ)*(-1355776/4303865 : ℝ)+(-8809941224531 : ℝ)*(4084743/4303865 : ℝ) ≤ (1250905650000000 : ℝ)*(23101406512494571581/1676576377929100000000 : ℝ)+(-1452235722761 : ℝ)

private theorem check31 : claim31 := by
  unfold claim31
  norm_num

def claim32 : Prop :=
  (-4559138543378 : ℝ)*(-1355776/4303865 : ℝ)+(3179387338828 : ℝ)*(4084743/4303865 : ℝ) ≤ (386026600000000 : ℝ)*(23101406512494571581/1676576377929100000000 : ℝ)+(-243115717937 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  norm_num

def claim33 : Prop :=
  (-3779970733739 : ℝ)*(-1355776/4303865 : ℝ)+(-2579348196906 : ℝ)*(4084743/4303865 : ℝ) ≤ (662611210000000 : ℝ)*(23101406512494571581/1676576377929100000000 : ℝ)+(-33031431008 : ℝ)

private theorem check33 : claim33 := by
  unfold claim33
  norm_num

def claim34 : Prop :=
  (-3383067836240 : ℝ)*(-1355776/4303865 : ℝ)+(21440521164663 : ℝ)*(4084743/4303865 : ℝ) ≤ (1558205360000000 : ℝ)*(23101406512494571581/1676576377929100000000 : ℝ)+(-55746434315 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  norm_num

def claim35 : Prop :=
  (-1363102665693 : ℝ)*(-1355776/4303865 : ℝ)+(31046009032168 : ℝ)*(4084743/4303865 : ℝ) ≤ (3893378590000000 : ℝ)*(23101406512494571581/1676576377929100000000 : ℝ)+(-895447152124 : ℝ)

private theorem check35 : claim35 := by
  unfold claim35
  norm_num

def claim36 : Prop :=
  (-576344089072 : ℝ)*(-1355776/4303865 : ℝ)+(941187644450 : ℝ)*(4084743/4303865 : ℝ) ≤ (78983540000000 : ℝ)*(23101406512494571581/1676576377929100000000 : ℝ)+(-13470286389 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  norm_num

def claim37 : Prop :=
  (-511709835655 : ℝ)*(-1355776/4303865 : ℝ)+(399645832003 : ℝ)*(4084743/4303865 : ℝ) ≤ (62658640000000 : ℝ)*(23101406512494571581/1676576377929100000000 : ℝ)+(-6681714642 : ℝ)

private theorem check37 : claim37 := by
  unfold claim37
  norm_num

def claim38 : Prop :=
  (-222268872529 : ℝ)*(-1355776/4303865 : ℝ)+(-6508292297 : ℝ)*(4084743/4303865 : ℝ) ≤ (310650700000000 : ℝ)*(23101406512494571581/1676576377929100000000 : ℝ)+(-7008572104 : ℝ)

private theorem check38 : claim38 := by
  unfold claim38
  norm_num

def claim39 : Prop :=
  (-54667126648 : ℝ)*(-1355776/4303865 : ℝ)+(-688406254281 : ℝ)*(4084743/4303865 : ℝ) ≤ (39469910000000 : ℝ)*(23101406512494571581/1676576377929100000000 : ℝ)+(-18102857347 : ℝ)

private theorem check39 : claim39 := by
  unfold claim39
  norm_num

def claim40 : Prop :=
  (-51945232210 : ℝ)*(-1355776/4303865 : ℝ)+(-1034759308356 : ℝ)*(4084743/4303865 : ℝ) ≤ (60026940000000 : ℝ)*(23101406512494571581/1676576377929100000000 : ℝ)+(-7095000321 : ℝ)

private theorem check40 : claim40 := by
  unfold claim40
  norm_num

def claim41 : Prop :=
  (-46727244293 : ℝ)*(-1355776/4303865 : ℝ)+(1203297270617 : ℝ)*(4084743/4303865 : ℝ) ≤ (679182870000000 : ℝ)*(23101406512494571581/1676576377929100000000 : ℝ)+(-12838572874 : ℝ)

private theorem check41 : claim41 := by
  unfold claim41
  norm_num

def claim42 : Prop :=
  (0 : ℝ)*(-1355776/4303865 : ℝ)+(0 : ℝ)*(4084743/4303865 : ℝ) ≤ (700710000000 : ℝ)*(23101406512494571581/1676576377929100000000 : ℝ)+(-1799285717 : ℝ)

private theorem check42 : claim42 := by
  unfold claim42
  norm_num

def claim43 : Prop :=
  (46727244293 : ℝ)*(-1355776/4303865 : ℝ)+(-1203297270617 : ℝ)*(4084743/4303865 : ℝ) ≤ (725771790000000 : ℝ)*(23101406512494571581/1676576377929100000000 : ℝ)+(-12838572874 : ℝ)

private theorem check43 : claim43 := by
  unfold claim43
  norm_num

def claim44 : Prop :=
  (222268872529 : ℝ)*(-1355776/4303865 : ℝ)+(6508292297 : ℝ)*(4084743/4303865 : ℝ) ≤ (169937720000000 : ℝ)*(23101406512494571581/1676576377929100000000 : ℝ)+(-7008572104 : ℝ)

private theorem check44 : claim44 := by
  unfold claim44
  norm_num

def claim45 : Prop :=
  (3304029887165 : ℝ)*(-1355776/4303865 : ℝ)+(18142954990389 : ℝ)*(4084743/4303865 : ℝ) ≤ (1220576060000000 : ℝ)*(23101406512494571581/1676576377929100000000 : ℝ)+(-496485004424 : ℝ)

private theorem check45 : claim45 := by
  unfold claim45
  norm_num

def claim46 : Prop :=
  (4132224844517 : ℝ)*(-1355776/4303865 : ℝ)+(-78531369613 : ℝ)*(4084743/4303865 : ℝ) ≤ (212630910000000 : ℝ)*(23101406512494571581/1676576377929100000000 : ℝ)+(-25850001587 : ℝ)

private theorem check46 : claim46 := by
  unfold claim46
  norm_num

def claim47 : Prop :=
  (8703299015110 : ℝ)*(-1355776/4303865 : ℝ)+(14766709777714 : ℝ)*(4084743/4303865 : ℝ) ≤ (970792010000000 : ℝ)*(23101406512494571581/1676576377929100000000 : ℝ)+(-417717147589 : ℝ)

private theorem check47 : claim47 := by
  unfold claim47
  norm_num

def claim48 : Prop :=
  (8859105113411 : ℝ)*(-1355776/4303865 : ℝ)+(11313776255822 : ℝ)*(4084743/4303865 : ℝ) ≤ (894861790000000 : ℝ)*(23101406512494571581/1676576377929100000000 : ℝ)+(-46875718574 : ℝ)

private theorem check48 : claim48 := by
  unfold claim48
  norm_num

def claim49 : Prop :=
  (17091939975742 : ℝ)*(-1355776/4303865 : ℝ)+(-10496032912469 : ℝ)*(4084743/4303865 : ℝ) ≤ (1495093420000000 : ℝ)*(23101406512494571581/1676576377929100000000 : ℝ)+(-171427150059 : ℝ)

private theorem check49 : claim49 := by
  unfold claim49
  norm_num

def claim50 : Prop :=
  (22463959786227 : ℝ)*(-1355776/4303865 : ℝ)+(-19958328063069 : ℝ)*(4084743/4303865 : ℝ) ≤ (1170987590000000 : ℝ)*(23101406512494571581/1676576377929100000000 : ℝ)+(-149301436132 : ℝ)

private theorem check50 : claim50 := by
  unfold claim50
  norm_num

theorem constraints : (((((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ (claim9 ∧ (claim10 ∧ claim11)))) ∧ (((claim12 ∧ (claim13 ∧ claim14)) ∧ (claim15 ∧ (claim16 ∧ claim17))) ∧ ((claim18 ∧ (claim19 ∧ claim20)) ∧ ((claim21 ∧ claim22) ∧ (claim23 ∧ claim24))))) ∧ ((((claim25 ∧ (claim26 ∧ claim27)) ∧ (claim28 ∧ (claim29 ∧ claim30))) ∧ ((claim31 ∧ (claim32 ∧ claim33)) ∧ ((claim34 ∧ claim35) ∧ (claim36 ∧ claim37)))) ∧ (((claim38 ∧ (claim39 ∧ claim40)) ∧ (claim41 ∧ (claim42 ∧ claim43))) ∧ ((claim44 ∧ (claim45 ∧ claim46)) ∧ ((claim47 ∧ claim48) ∧ (claim49 ∧ claim50)))))) :=
  ⟨⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨check9, ⟨check10, check11⟩⟩⟩⟩, ⟨⟨⟨check12, ⟨check13, check14⟩⟩, ⟨check15, ⟨check16, check17⟩⟩⟩, ⟨⟨check18, ⟨check19, check20⟩⟩, ⟨⟨check21, check22⟩, ⟨check23, check24⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check25, ⟨check26, check27⟩⟩, ⟨check28, ⟨check29, check30⟩⟩⟩, ⟨⟨check31, ⟨check32, check33⟩⟩, ⟨⟨check34, check35⟩, ⟨check36, check37⟩⟩⟩⟩, ⟨⟨⟨check38, ⟨check39, check40⟩⟩, ⟨check41, ⟨check42, check43⟩⟩⟩, ⟨⟨check44, ⟨check45, check46⟩⟩, ⟨⟨check47, check48⟩, ⟨check49, check50⟩⟩⟩⟩⟩⟩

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
