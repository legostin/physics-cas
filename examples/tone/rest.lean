-- Whole-circle cap and witnesses for the compiled contrasts only.
-- Exposure bounds, construction of the rows and physical projections are external.
import PhysicsCAS.Tone

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (10742330869571 : ℝ) (75783879520078 : ℝ) (5722891120000000 : ℝ) (256032875272 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (34044920288734 : ℝ) (6150770050179 : ℝ) (1460299320000000 : ℝ) (182427154405 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (115547642712490281250000/1306556379157933268957 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro A t hA left right s15 s16
  by_cases h0 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s16 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s15 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim1 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (-24241863999367 : ℝ) (59721111144669 : ℝ) (4424599700000000 : ℝ) (309194303927 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (1879467281258 : ℝ) (1996927916520 : ℝ) (213479520000000 : ℝ) (35630573173 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (1881626908948 : ℝ) (1150138274464 : ℝ) (163055920000000 : ℝ) (26918572777 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (115547642712490281250000/1306556379157933268957 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro A t hA left right s0 s5 s7
  by_cases h0 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s7 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  by_cases h1 : t ≤ (12223/16384 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 h1 s5 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l1 := (lt_of_not_ge h1).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l1 right s0 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim2 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (59721111144669 : ℝ) (24241863999367 : ℝ) (4424599700000000 : ℝ) (309194303927 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (4056665642644 : ℝ) (7292680693817 : ℝ) (448177880000000 : ℝ) (40574288001 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (115547642712490281250000/1306556379157933268957 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro A t hA left right s0 s2
  by_cases h0 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s0 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s2 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim3 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (35260911208517 : ℝ) (-1454379117594 : ℝ) (2246254100000000 : ℝ) (203374297551 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (-6150770050179 : ℝ) (34044920288734 : ℝ) (1460299320000000 : ℝ) (182427154405 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (115547642712490281250000/1306556379157933268957 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro A t hA left right s6 s16
  by_cases h0 : t ≤ (3/8 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s6 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s16 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim4 : Prop :=
  ∀ A x y : ℝ, 0 ≤ A → x^2+y^2=1 →
    ToneLaw.Seen A (-59721111144669 : ℝ) (-24241863999367 : ℝ) (4424599700000000 : ℝ) (309194303927 : ℝ) x y →
    ToneLaw.Seen A (-4056665642644 : ℝ) (-7292680693817 : ℝ) (448177880000000 : ℝ) (40574288001 : ℝ) x y →
    ToneLaw.Seen A (-1996927916520 : ℝ) (1879467281258 : ℝ) (213479520000000 : ℝ) (35630573173 : ℝ) x y →
    ToneLaw.Seen A (-1454379117594 : ℝ) (-35260911208517 : ℝ) (2246254100000000 : ℝ) (203374297551 : ℝ) x y →
    ToneLaw.Seen A (-1150138274464 : ℝ) (1881626908948 : ℝ) (163055920000000 : ℝ) (26918572777 : ℝ) x y →
    ToneLaw.Seen A (10742330869571 : ℝ) (75783879520078 : ℝ) (5722891120000000 : ℝ) (256032875272 : ℝ) x y →
    ToneLaw.Seen A (34044920288734 : ℝ) (6150770050179 : ℝ) (1460299320000000 : ℝ) (182427154405 : ℝ) x y →
    A / (8990909627454849/1000000000000000 : ℝ) ≤ (115547642712490281250000000000000000000/11747130328183610243792678338490822493 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro A x y hA hc s0 s2 s5 s6 s7 s15 s16
  rw [div_le_iff₀ (show 0 < (8990909627454849/1000000000000000 : ℝ) by norm_num)]
  rw [show (115547642712490281250000000000000000000/11747130328183610243792678338490822493 : ℝ)*(8990909627454849/1000000000000000 : ℝ) = (115547642712490281250000/1306556379157933268957 : ℝ) by norm_num]
  rcases ToneLaw.circle hc with ⟨t,l,h,H|H|H|H⟩
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s15 s16
    exact check0 A t hA l h s15 s16
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s0 s5 s7
    exact check1 A t hA l h (ToneLaw.rot1 s0) (ToneLaw.rot1 s5) (ToneLaw.rot1 s7)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s0 s2
    exact check2 A t hA l h (ToneLaw.rot2 s0) (ToneLaw.rot2 s2)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s6 s16
    exact check3 A t hA l h (ToneLaw.rot3 s6) (ToneLaw.rot3 s16)

def claim5 : Prop :=
  (-400523264/417837185 : ℝ)^2+(119033727/417837185 : ℝ)^2=1

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  0 ≤ (1008648303965464071841/89199681691951200000000 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (-59721111144669 : ℝ)*(-400523264/417837185 : ℝ)+(-24241863999367 : ℝ)*(119033727/417837185 : ℝ) ≤ (4424599700000000 : ℝ)*(1008648303965464071841/89199681691951200000000 : ℝ)+(309194303927 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (-4193431546209 : ℝ)*(-400523264/417837185 : ℝ)+(-968789341452 : ℝ)*(119033727/417837185 : ℝ) ≤ (339384790000000 : ℝ)*(1008648303965464071841/89199681691951200000000 : ℝ)+(21497144071 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  (-4056665642644 : ℝ)*(-400523264/417837185 : ℝ)+(-7292680693817 : ℝ)*(119033727/417837185 : ℝ) ≤ (448177880000000 : ℝ)*(1008648303965464071841/89199681691951200000000 : ℝ)+(40574288001 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (-3779970733739 : ℝ)*(-400523264/417837185 : ℝ)+(-2579348196906 : ℝ)*(119033727/417837185 : ℝ) ≤ (662611210000000 : ℝ)*(1008648303965464071841/89199681691951200000000 : ℝ)+(33031431008 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  (-3635329475671 : ℝ)*(-400523264/417837185 : ℝ)+(-2557418881550 : ℝ)*(119033727/417837185 : ℝ) ≤ (632781050000000 : ℝ)*(1008648303965464071841/89199681691951200000000 : ℝ)+(41014287740 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  (-1996927916520 : ℝ)*(-400523264/417837185 : ℝ)+(1879467281258 : ℝ)*(119033727/417837185 : ℝ) ≤ (213479520000000 : ℝ)*(1008648303965464071841/89199681691951200000000 : ℝ)+(35630573173 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (-1454379117594 : ℝ)*(-400523264/417837185 : ℝ)+(-35260911208517 : ℝ)*(119033727/417837185 : ℝ) ≤ (2246254100000000 : ℝ)*(1008648303965464071841/89199681691951200000000 : ℝ)+(203374297551 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  (-1150138274464 : ℝ)*(-400523264/417837185 : ℝ)+(1881626908948 : ℝ)*(119033727/417837185 : ℝ) ≤ (163055920000000 : ℝ)*(1008648303965464071841/89199681691951200000000 : ℝ)+(26918572777 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  (-1020869767630 : ℝ)*(-400523264/417837185 : ℝ)+(798543284054 : ℝ)*(119033727/417837185 : ℝ) ≤ (130406120000000 : ℝ)*(1008648303965464071841/89199681691951200000000 : ℝ)+(13341429283 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  (-222268872529 : ℝ)*(-400523264/417837185 : ℝ)+(-6508292297 : ℝ)*(119033727/417837185 : ℝ) ≤ (310650700000000 : ℝ)*(1008648303965464071841/89199681691951200000000 : ℝ)+(7008572104 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  (-46727244293 : ℝ)*(-400523264/417837185 : ℝ)+(1203297270617 : ℝ)*(119033727/417837185 : ℝ) ≤ (679182870000000 : ℝ)*(1008648303965464071841/89199681691951200000000 : ℝ)+(12838572874 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  (46727244293 : ℝ)*(-400523264/417837185 : ℝ)+(-1203297270617 : ℝ)*(119033727/417837185 : ℝ) ≤ (725771790000000 : ℝ)*(1008648303965464071841/89199681691951200000000 : ℝ)+(12838572874 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  (222268872529 : ℝ)*(-400523264/417837185 : ℝ)+(6508292297 : ℝ)*(119033727/417837185 : ℝ) ≤ (169937720000000 : ℝ)*(1008648303965464071841/89199681691951200000000 : ℝ)+(7008572104 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  (2266334720888 : ℝ)*(-400523264/417837185 : ℝ)+(1730211637517 : ℝ)*(119033727/417837185 : ℝ) ≤ (227781120000000 : ℝ)*(1008648303965464071841/89199681691951200000000 : ℝ)+(11518572498 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  (5521884750308 : ℝ)*(-400523264/417837185 : ℝ)+(-3492812890657 : ℝ)*(119033727/417837185 : ℝ) ≤ (540138610000000 : ℝ)*(1008648303965464071841/89199681691951200000000 : ℝ)+(52391431122 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  (10742330869571 : ℝ)*(-400523264/417837185 : ℝ)+(75783879520078 : ℝ)*(119033727/417837185 : ℝ) ≤ (5722891120000000 : ℝ)*(1008648303965464071841/89199681691951200000000 : ℝ)+(256032875272 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  (34044920288734 : ℝ)*(-400523264/417837185 : ℝ)+(6150770050179 : ℝ)*(119033727/417837185 : ℝ) ≤ (1460299320000000 : ℝ)*(1008648303965464071841/89199681691951200000000 : ℝ)+(182427154405 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  (-101498880/105486889 : ℝ)^2+(28730839/105486889 : ℝ)^2=1

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  0 ≤ (86814392382803813953/7506430143337760000000 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  (-59721111144669 : ℝ)*(-101498880/105486889 : ℝ)+(-24241863999367 : ℝ)*(28730839/105486889 : ℝ) ≤ (4424599700000000 : ℝ)*(86814392382803813953/7506430143337760000000 : ℝ)+(-309194303927 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

def claim27 : Prop :=
  (-4193431546209 : ℝ)*(-101498880/105486889 : ℝ)+(-968789341452 : ℝ)*(28730839/105486889 : ℝ) ≤ (339384790000000 : ℝ)*(86814392382803813953/7506430143337760000000 : ℝ)+(-21497144071 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  norm_num

def claim28 : Prop :=
  (-4056665642644 : ℝ)*(-101498880/105486889 : ℝ)+(-7292680693817 : ℝ)*(28730839/105486889 : ℝ) ≤ (448177880000000 : ℝ)*(86814392382803813953/7506430143337760000000 : ℝ)+(-40574288001 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  (-3779970733739 : ℝ)*(-101498880/105486889 : ℝ)+(-2579348196906 : ℝ)*(28730839/105486889 : ℝ) ≤ (662611210000000 : ℝ)*(86814392382803813953/7506430143337760000000 : ℝ)+(-33031431008 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  norm_num

def claim30 : Prop :=
  (-3635329475671 : ℝ)*(-101498880/105486889 : ℝ)+(-2557418881550 : ℝ)*(28730839/105486889 : ℝ) ≤ (632781050000000 : ℝ)*(86814392382803813953/7506430143337760000000 : ℝ)+(-41014287740 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  (-1996927916520 : ℝ)*(-101498880/105486889 : ℝ)+(1879467281258 : ℝ)*(28730839/105486889 : ℝ) ≤ (213479520000000 : ℝ)*(86814392382803813953/7506430143337760000000 : ℝ)+(-35630573173 : ℝ)

private theorem check31 : claim31 := by
  unfold claim31
  norm_num

def claim32 : Prop :=
  (-1454379117594 : ℝ)*(-101498880/105486889 : ℝ)+(-35260911208517 : ℝ)*(28730839/105486889 : ℝ) ≤ (2246254100000000 : ℝ)*(86814392382803813953/7506430143337760000000 : ℝ)+(-203374297551 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  norm_num

def claim33 : Prop :=
  (-1150138274464 : ℝ)*(-101498880/105486889 : ℝ)+(1881626908948 : ℝ)*(28730839/105486889 : ℝ) ≤ (163055920000000 : ℝ)*(86814392382803813953/7506430143337760000000 : ℝ)+(-26918572777 : ℝ)

private theorem check33 : claim33 := by
  unfold claim33
  norm_num

def claim34 : Prop :=
  (-1020869767630 : ℝ)*(-101498880/105486889 : ℝ)+(798543284054 : ℝ)*(28730839/105486889 : ℝ) ≤ (130406120000000 : ℝ)*(86814392382803813953/7506430143337760000000 : ℝ)+(-13341429283 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  norm_num

def claim35 : Prop :=
  (-222268872529 : ℝ)*(-101498880/105486889 : ℝ)+(-6508292297 : ℝ)*(28730839/105486889 : ℝ) ≤ (310650700000000 : ℝ)*(86814392382803813953/7506430143337760000000 : ℝ)+(-7008572104 : ℝ)

private theorem check35 : claim35 := by
  unfold claim35
  norm_num

def claim36 : Prop :=
  (-46727244293 : ℝ)*(-101498880/105486889 : ℝ)+(1203297270617 : ℝ)*(28730839/105486889 : ℝ) ≤ (679182870000000 : ℝ)*(86814392382803813953/7506430143337760000000 : ℝ)+(-12838572874 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  norm_num

def claim37 : Prop :=
  (46727244293 : ℝ)*(-101498880/105486889 : ℝ)+(-1203297270617 : ℝ)*(28730839/105486889 : ℝ) ≤ (725771790000000 : ℝ)*(86814392382803813953/7506430143337760000000 : ℝ)+(-12838572874 : ℝ)

private theorem check37 : claim37 := by
  unfold claim37
  norm_num

def claim38 : Prop :=
  (222268872529 : ℝ)*(-101498880/105486889 : ℝ)+(6508292297 : ℝ)*(28730839/105486889 : ℝ) ≤ (169937720000000 : ℝ)*(86814392382803813953/7506430143337760000000 : ℝ)+(-7008572104 : ℝ)

private theorem check38 : claim38 := by
  unfold claim38
  norm_num

def claim39 : Prop :=
  (2266334720888 : ℝ)*(-101498880/105486889 : ℝ)+(1730211637517 : ℝ)*(28730839/105486889 : ℝ) ≤ (227781120000000 : ℝ)*(86814392382803813953/7506430143337760000000 : ℝ)+(-11518572498 : ℝ)

private theorem check39 : claim39 := by
  unfold claim39
  norm_num

def claim40 : Prop :=
  (5521884750308 : ℝ)*(-101498880/105486889 : ℝ)+(-3492812890657 : ℝ)*(28730839/105486889 : ℝ) ≤ (540138610000000 : ℝ)*(86814392382803813953/7506430143337760000000 : ℝ)+(-52391431122 : ℝ)

private theorem check40 : claim40 := by
  unfold claim40
  norm_num

def claim41 : Prop :=
  (10742330869571 : ℝ)*(-101498880/105486889 : ℝ)+(75783879520078 : ℝ)*(28730839/105486889 : ℝ) ≤ (5722891120000000 : ℝ)*(86814392382803813953/7506430143337760000000 : ℝ)+(-256032875272 : ℝ)

private theorem check41 : claim41 := by
  unfold claim41
  norm_num

def claim42 : Prop :=
  (34044920288734 : ℝ)*(-101498880/105486889 : ℝ)+(6150770050179 : ℝ)*(28730839/105486889 : ℝ) ≤ (1460299320000000 : ℝ)*(86814392382803813953/7506430143337760000000 : ℝ)+(-182427154405 : ℝ)

private theorem check42 : claim42 := by
  unfold claim42
  norm_num

theorem constraints : (((((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) ∧ ((claim5 ∧ claim6) ∧ (claim7 ∧ (claim8 ∧ claim9)))) ∧ (((claim10 ∧ claim11) ∧ (claim12 ∧ (claim13 ∧ claim14))) ∧ ((claim15 ∧ (claim16 ∧ claim17)) ∧ (claim18 ∧ (claim19 ∧ claim20))))) ∧ ((((claim21 ∧ claim22) ∧ (claim23 ∧ (claim24 ∧ claim25))) ∧ ((claim26 ∧ (claim27 ∧ claim28)) ∧ (claim29 ∧ (claim30 ∧ claim31)))) ∧ (((claim32 ∧ claim33) ∧ (claim34 ∧ (claim35 ∧ claim36))) ∧ ((claim37 ∧ (claim38 ∧ claim39)) ∧ (claim40 ∧ (claim41 ∧ claim42)))))) :=
  ⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩, ⟨⟨check5, check6⟩, ⟨check7, ⟨check8, check9⟩⟩⟩⟩, ⟨⟨⟨check10, check11⟩, ⟨check12, ⟨check13, check14⟩⟩⟩, ⟨⟨check15, ⟨check16, check17⟩⟩, ⟨check18, ⟨check19, check20⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check21, check22⟩, ⟨check23, ⟨check24, check25⟩⟩⟩, ⟨⟨check26, ⟨check27, check28⟩⟩, ⟨check29, ⟨check30, check31⟩⟩⟩⟩, ⟨⟨⟨check32, check33⟩, ⟨check34, ⟨check35, check36⟩⟩⟩, ⟨⟨check37, ⟨check38, check39⟩⟩, ⟨check40, ⟨check41, check42⟩⟩⟩⟩⟩⟩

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
