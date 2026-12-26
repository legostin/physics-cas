-- Whole-circle cap and witnesses for the compiled contrasts only.
-- Exposure bounds, construction of the rows and physical projections are external.
import PhysicsCAS.Tone

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (-4371339806118 : ℝ) (53022057050977 : ℝ) (3637131580000000 : ℝ) (1352560027768 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (13529813418456 : ℝ) (10277620012033 : ℝ) (1222570510000000 : ℝ) (90003580249 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (14722356862709 : ℝ) (-3817444249775 : ℝ) (781000590000000 : ℝ) (375952503963 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (114761218131094430000000/1408538881171446755159 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro A t hA left right s5 s15 s16
  by_cases h0 : t ≤ (1/4 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s16 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  by_cases h1 : t ≤ (5173/8192 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 h1 s15 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l1 := (lt_of_not_ge h1).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l1 right s5 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim1 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (49540002252592 : ℝ) (99402100271153 : ℝ) (7489976180000000 : ℝ) (2593242174928 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (114974249910976 : ℝ) (92488646332884 : ℝ) (8116590290000000 : ℝ) (5039744324209 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (114761218131094430000000/1408538881171446755159 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro A t hA left right s0 s1
  by_cases h0 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s1 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s0 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim2 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (99402100271153 : ℝ) (-49540002252592 : ℝ) (7489976180000000 : ℝ) (2593242174928 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (35317735077413 : ℝ) (39828081086948 : ℝ) (3047118850000000 : ℝ) (196821448101 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (-42055664968074 : ℝ) (116685942693700 : ℝ) (4702094300000000 : ℝ) (3475960748121 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (114761218131094430000000/1408538881171446755159 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro A t hA left right s0 s3 s18
  by_cases h0 : t ≤ (1/32 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s0 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  by_cases h1 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 h1 s3 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l1 := (lt_of_not_ge h1).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l1 right s18 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim3 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (3817444249775 : ℝ) (14722356862709 : ℝ) (781000590000000 : ℝ) (375952503963 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (32171121112825 : ℝ) (16441828343537 : ℝ) (1367336800000000 : ℝ) (919246438333 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (114761218131094430000000/1408538881171446755159 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro A t hA left right s16 s17
  by_cases h0 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s17 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s16 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim4 : Prop :=
  ∀ A x y : ℝ, 0 ≤ A → x^2+y^2=1 →
    ToneLaw.Seen A (-99402100271153 : ℝ) (49540002252592 : ℝ) (7489976180000000 : ℝ) (2593242174928 : ℝ) x y →
    ToneLaw.Seen A (-92488646332884 : ℝ) (114974249910976 : ℝ) (8116590290000000 : ℝ) (5039744324209 : ℝ) x y →
    ToneLaw.Seen A (-35317735077413 : ℝ) (-39828081086948 : ℝ) (3047118850000000 : ℝ) (196821448101 : ℝ) x y →
    ToneLaw.Seen A (-4371339806118 : ℝ) (53022057050977 : ℝ) (3637131580000000 : ℝ) (1352560027768 : ℝ) x y →
    ToneLaw.Seen A (13529813418456 : ℝ) (10277620012033 : ℝ) (1222570510000000 : ℝ) (90003580249 : ℝ) x y →
    ToneLaw.Seen A (14722356862709 : ℝ) (-3817444249775 : ℝ) (781000590000000 : ℝ) (375952503963 : ℝ) x y →
    ToneLaw.Seen A (16441828343537 : ℝ) (-32171121112825 : ℝ) (1367336800000000 : ℝ) (919246438333 : ℝ) x y →
    ToneLaw.Seen A (42055664968074 : ℝ) (-116685942693700 : ℝ) (4702094300000000 : ℝ) (3475960748121 : ℝ) x y →
    A / (8990909627454849/1000000000000000 : ℝ) ≤ (114761218131094430000000000000000000000/12664045787368842170038916400830315991 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro A x y hA hc s0 s1 s3 s5 s15 s16 s17 s18
  rw [div_le_iff₀ (show 0 < (8990909627454849/1000000000000000 : ℝ) by norm_num)]
  rw [show (114761218131094430000000000000000000000/12664045787368842170038916400830315991 : ℝ)*(8990909627454849/1000000000000000 : ℝ) = (114761218131094430000000/1408538881171446755159 : ℝ) by norm_num]
  rcases ToneLaw.circle hc with ⟨t,l,h,H|H|H|H⟩
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s5 s15 s16
    exact check0 A t hA l h s5 s15 s16
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s0 s1
    exact check1 A t hA l h (ToneLaw.rot1 s0) (ToneLaw.rot1 s1)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s0 s3 s18
    exact check2 A t hA l h (ToneLaw.rot2 s0) (ToneLaw.rot2 s3) (ToneLaw.rot2 s18)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s16 s17
    exact check3 A t hA l h (ToneLaw.rot3 s16) (ToneLaw.rot3 s17)

def claim5 : Prop :=
  (40348935/93868793 : ℝ)^2+(84754432/93868793 : ℝ)^2=1

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  0 ≤ (419051224586055425171/34141315139678294000000 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (-99402100271153 : ℝ)*(40348935/93868793 : ℝ)+(49540002252592 : ℝ)*(84754432/93868793 : ℝ) ≤ (7489976180000000 : ℝ)*(419051224586055425171/34141315139678294000000 : ℝ)+(2593242174928 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (-92488646332884 : ℝ)*(40348935/93868793 : ℝ)+(114974249910976 : ℝ)*(84754432/93868793 : ℝ) ≤ (8116590290000000 : ℝ)*(419051224586055425171/34141315139678294000000 : ℝ)+(5039744324209 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  (-82949363960608 : ℝ)*(40348935/93868793 : ℝ)+(51346272340837 : ℝ)*(84754432/93868793 : ℝ) ≤ (6959910980000000 : ℝ)*(419051224586055425171/34141315139678294000000 : ℝ)+(3626574312633 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (-35317735077413 : ℝ)*(40348935/93868793 : ℝ)+(-39828081086948 : ℝ)*(84754432/93868793 : ℝ) ≤ (3047118850000000 : ℝ)*(419051224586055425171/34141315139678294000000 : ℝ)+(196821448101 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  (-5525819914085 : ℝ)*(40348935/93868793 : ℝ)+(-3222224105807 : ℝ)*(84754432/93868793 : ℝ) ≤ (660885100000000 : ℝ)*(419051224586055425171/34141315139678294000000 : ℝ)+(58433577365 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  (-4371339806118 : ℝ)*(40348935/93868793 : ℝ)+(53022057050977 : ℝ)*(84754432/93868793 : ℝ) ≤ (3637131580000000 : ℝ)*(419051224586055425171/34141315139678294000000 : ℝ)+(1352560027768 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (-4030548944162 : ℝ)*(40348935/93868793 : ℝ)+(5340885387041 : ℝ)*(84754432/93868793 : ℝ) ≤ (1026908675000000 : ℝ)*(419051224586055425171/34141315139678294000000 : ℝ)+(169774527097 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  (-1635272255735 : ℝ)*(40348935/93868793 : ℝ)+(-398318197227 : ℝ)*(84754432/93868793 : ℝ) ≤ (947400710000000 : ℝ)*(419051224586055425171/34141315139678294000000 : ℝ)+(9059288234 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  (-1542946698063 : ℝ)*(40348935/93868793 : ℝ)+(50557815145789 : ℝ)*(84754432/93868793 : ℝ) ≤ (4121683120000000 : ℝ)*(419051224586055425171/34141315139678294000000 : ℝ)+(1358075738275 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  (-16578217977 : ℝ)*(40348935/93868793 : ℝ)+(-120126269894 : ℝ)*(84754432/93868793 : ℝ) ≤ (135687070000000 : ℝ)*(419051224586055425171/34141315139678294000000 : ℝ)+(2325714698 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  (0 : ℝ)*(40348935/93868793 : ℝ)+(0 : ℝ)*(84754432/93868793 : ℝ) ≤ (35035500000 : ℝ)*(419051224586055425171/34141315139678294000000 : ℝ)+(44982143 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  (16578217977 : ℝ)*(40348935/93868793 : ℝ)+(120126269894 : ℝ)*(84754432/93868793 : ℝ) ≤ (125664290000000 : ℝ)*(419051224586055425171/34141315139678294000000 : ℝ)+(2325714698 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  (1635272255735 : ℝ)*(40348935/93868793 : ℝ)+(398318197227 : ℝ)*(84754432/93868793 : ℝ) ≤ (1210225090000000 : ℝ)*(419051224586055425171/34141315139678294000000 : ℝ)+(9059288234 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  (10828079375019 : ℝ)*(40348935/93868793 : ℝ)+(-17761960487990 : ℝ)*(84754432/93868793 : ℝ) ≤ (1512392950000000 : ℝ)*(419051224586055425171/34141315139678294000000 : ℝ)+(516626797236 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  (11029167309872 : ℝ)*(40348935/93868793 : ℝ)+(8175712166044 : ℝ)*(84754432/93868793 : ℝ) ≤ (1206838990000000 : ℝ)*(419051224586055425171/34141315139678294000000 : ℝ)+(94010722369 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  (13529813418456 : ℝ)*(40348935/93868793 : ℝ)+(10277620012033 : ℝ)*(84754432/93868793 : ℝ) ≤ (1222570510000000 : ℝ)*(419051224586055425171/34141315139678294000000 : ℝ)+(90003580249 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  (14722356862709 : ℝ)*(40348935/93868793 : ℝ)+(-3817444249775 : ℝ)*(84754432/93868793 : ℝ) ≤ (781000590000000 : ℝ)*(419051224586055425171/34141315139678294000000 : ℝ)+(375952503963 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  (16441828343537 : ℝ)*(40348935/93868793 : ℝ)+(-32171121112825 : ℝ)*(84754432/93868793 : ℝ) ≤ (1367336800000000 : ℝ)*(419051224586055425171/34141315139678294000000 : ℝ)+(919246438333 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  (42055664968074 : ℝ)*(40348935/93868793 : ℝ)+(-116685942693700 : ℝ)*(84754432/93868793 : ℝ) ≤ (4702094300000000 : ℝ)*(419051224586055425171/34141315139678294000000 : ℝ)+(3475960748121 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  (108497114384162 : ℝ)*(40348935/93868793 : ℝ)+(-55684850950157 : ℝ)*(84754432/93868793 : ℝ) ≤ (6386899020000000 : ℝ)*(419051224586055425171/34141315139678294000000 : ℝ)+(4205685033456 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

def claim27 : Prop :=
  (42833535/91384193 : ℝ)^2+(80723968/91384193 : ℝ)^2=1

private theorem check27 : claim27 := by
  unfold claim27
  norm_num

def claim28 : Prop :=
  0 ≤ (1417404910118581832961/111723619441948430000000 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  (-99402100271153 : ℝ)*(42833535/91384193 : ℝ)+(49540002252592 : ℝ)*(80723968/91384193 : ℝ) ≤ (7489976180000000 : ℝ)*(1417404910118581832961/111723619441948430000000 : ℝ)+(-2593242174928 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  norm_num

def claim30 : Prop :=
  (-92488646332884 : ℝ)*(42833535/91384193 : ℝ)+(114974249910976 : ℝ)*(80723968/91384193 : ℝ) ≤ (8116590290000000 : ℝ)*(1417404910118581832961/111723619441948430000000 : ℝ)+(-5039744324209 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  (-82949363960608 : ℝ)*(42833535/91384193 : ℝ)+(51346272340837 : ℝ)*(80723968/91384193 : ℝ) ≤ (6959910980000000 : ℝ)*(1417404910118581832961/111723619441948430000000 : ℝ)+(-3626574312633 : ℝ)

private theorem check31 : claim31 := by
  unfold claim31
  norm_num

def claim32 : Prop :=
  (-35317735077413 : ℝ)*(42833535/91384193 : ℝ)+(-39828081086948 : ℝ)*(80723968/91384193 : ℝ) ≤ (3047118850000000 : ℝ)*(1417404910118581832961/111723619441948430000000 : ℝ)+(-196821448101 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  norm_num

def claim33 : Prop :=
  (-5525819914085 : ℝ)*(42833535/91384193 : ℝ)+(-3222224105807 : ℝ)*(80723968/91384193 : ℝ) ≤ (660885100000000 : ℝ)*(1417404910118581832961/111723619441948430000000 : ℝ)+(-58433577365 : ℝ)

private theorem check33 : claim33 := by
  unfold claim33
  norm_num

def claim34 : Prop :=
  (-4371339806118 : ℝ)*(42833535/91384193 : ℝ)+(53022057050977 : ℝ)*(80723968/91384193 : ℝ) ≤ (3637131580000000 : ℝ)*(1417404910118581832961/111723619441948430000000 : ℝ)+(-1352560027768 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  norm_num

def claim35 : Prop :=
  (-4030548944162 : ℝ)*(42833535/91384193 : ℝ)+(5340885387041 : ℝ)*(80723968/91384193 : ℝ) ≤ (1026908675000000 : ℝ)*(1417404910118581832961/111723619441948430000000 : ℝ)+(-169774527097 : ℝ)

private theorem check35 : claim35 := by
  unfold claim35
  norm_num

def claim36 : Prop :=
  (-1635272255735 : ℝ)*(42833535/91384193 : ℝ)+(-398318197227 : ℝ)*(80723968/91384193 : ℝ) ≤ (947400710000000 : ℝ)*(1417404910118581832961/111723619441948430000000 : ℝ)+(-9059288234 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  norm_num

def claim37 : Prop :=
  (-1542946698063 : ℝ)*(42833535/91384193 : ℝ)+(50557815145789 : ℝ)*(80723968/91384193 : ℝ) ≤ (4121683120000000 : ℝ)*(1417404910118581832961/111723619441948430000000 : ℝ)+(-1358075738275 : ℝ)

private theorem check37 : claim37 := by
  unfold claim37
  norm_num

def claim38 : Prop :=
  (-16578217977 : ℝ)*(42833535/91384193 : ℝ)+(-120126269894 : ℝ)*(80723968/91384193 : ℝ) ≤ (135687070000000 : ℝ)*(1417404910118581832961/111723619441948430000000 : ℝ)+(-2325714698 : ℝ)

private theorem check38 : claim38 := by
  unfold claim38
  norm_num

def claim39 : Prop :=
  (0 : ℝ)*(42833535/91384193 : ℝ)+(0 : ℝ)*(80723968/91384193 : ℝ) ≤ (35035500000 : ℝ)*(1417404910118581832961/111723619441948430000000 : ℝ)+(-44982143 : ℝ)

private theorem check39 : claim39 := by
  unfold claim39
  norm_num

def claim40 : Prop :=
  (16578217977 : ℝ)*(42833535/91384193 : ℝ)+(120126269894 : ℝ)*(80723968/91384193 : ℝ) ≤ (125664290000000 : ℝ)*(1417404910118581832961/111723619441948430000000 : ℝ)+(-2325714698 : ℝ)

private theorem check40 : claim40 := by
  unfold claim40
  norm_num

def claim41 : Prop :=
  (1635272255735 : ℝ)*(42833535/91384193 : ℝ)+(398318197227 : ℝ)*(80723968/91384193 : ℝ) ≤ (1210225090000000 : ℝ)*(1417404910118581832961/111723619441948430000000 : ℝ)+(-9059288234 : ℝ)

private theorem check41 : claim41 := by
  unfold claim41
  norm_num

def claim42 : Prop :=
  (10828079375019 : ℝ)*(42833535/91384193 : ℝ)+(-17761960487990 : ℝ)*(80723968/91384193 : ℝ) ≤ (1512392950000000 : ℝ)*(1417404910118581832961/111723619441948430000000 : ℝ)+(-516626797236 : ℝ)

private theorem check42 : claim42 := by
  unfold claim42
  norm_num

def claim43 : Prop :=
  (11029167309872 : ℝ)*(42833535/91384193 : ℝ)+(8175712166044 : ℝ)*(80723968/91384193 : ℝ) ≤ (1206838990000000 : ℝ)*(1417404910118581832961/111723619441948430000000 : ℝ)+(-94010722369 : ℝ)

private theorem check43 : claim43 := by
  unfold claim43
  norm_num

def claim44 : Prop :=
  (13529813418456 : ℝ)*(42833535/91384193 : ℝ)+(10277620012033 : ℝ)*(80723968/91384193 : ℝ) ≤ (1222570510000000 : ℝ)*(1417404910118581832961/111723619441948430000000 : ℝ)+(-90003580249 : ℝ)

private theorem check44 : claim44 := by
  unfold claim44
  norm_num

def claim45 : Prop :=
  (14722356862709 : ℝ)*(42833535/91384193 : ℝ)+(-3817444249775 : ℝ)*(80723968/91384193 : ℝ) ≤ (781000590000000 : ℝ)*(1417404910118581832961/111723619441948430000000 : ℝ)+(-375952503963 : ℝ)

private theorem check45 : claim45 := by
  unfold claim45
  norm_num

def claim46 : Prop :=
  (16441828343537 : ℝ)*(42833535/91384193 : ℝ)+(-32171121112825 : ℝ)*(80723968/91384193 : ℝ) ≤ (1367336800000000 : ℝ)*(1417404910118581832961/111723619441948430000000 : ℝ)+(-919246438333 : ℝ)

private theorem check46 : claim46 := by
  unfold claim46
  norm_num

def claim47 : Prop :=
  (42055664968074 : ℝ)*(42833535/91384193 : ℝ)+(-116685942693700 : ℝ)*(80723968/91384193 : ℝ) ≤ (4702094300000000 : ℝ)*(1417404910118581832961/111723619441948430000000 : ℝ)+(-3475960748121 : ℝ)

private theorem check47 : claim47 := by
  unfold claim47
  norm_num

def claim48 : Prop :=
  (108497114384162 : ℝ)*(42833535/91384193 : ℝ)+(-55684850950157 : ℝ)*(80723968/91384193 : ℝ) ≤ (6386899020000000 : ℝ)*(1417404910118581832961/111723619441948430000000 : ℝ)+(-4205685033456 : ℝ)

private theorem check48 : claim48 := by
  unfold claim48
  norm_num

theorem constraints : (((((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ (claim9 ∧ (claim10 ∧ claim11)))) ∧ (((claim12 ∧ (claim13 ∧ claim14)) ∧ (claim15 ∧ (claim16 ∧ claim17))) ∧ ((claim18 ∧ (claim19 ∧ claim20)) ∧ (claim21 ∧ (claim22 ∧ claim23))))) ∧ ((((claim24 ∧ (claim25 ∧ claim26)) ∧ (claim27 ∧ (claim28 ∧ claim29))) ∧ ((claim30 ∧ (claim31 ∧ claim32)) ∧ (claim33 ∧ (claim34 ∧ claim35)))) ∧ (((claim36 ∧ (claim37 ∧ claim38)) ∧ (claim39 ∧ (claim40 ∧ claim41))) ∧ ((claim42 ∧ (claim43 ∧ claim44)) ∧ ((claim45 ∧ claim46) ∧ (claim47 ∧ claim48)))))) :=
  ⟨⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨check9, ⟨check10, check11⟩⟩⟩⟩, ⟨⟨⟨check12, ⟨check13, check14⟩⟩, ⟨check15, ⟨check16, check17⟩⟩⟩, ⟨⟨check18, ⟨check19, check20⟩⟩, ⟨check21, ⟨check22, check23⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check24, ⟨check25, check26⟩⟩, ⟨check27, ⟨check28, check29⟩⟩⟩, ⟨⟨check30, ⟨check31, check32⟩⟩, ⟨check33, ⟨check34, check35⟩⟩⟩⟩, ⟨⟨⟨check36, ⟨check37, check38⟩⟩, ⟨check39, ⟨check40, check41⟩⟩⟩, ⟨⟨check42, ⟨check43, check44⟩⟩, ⟨⟨check45, check46⟩, ⟨check47, check48⟩⟩⟩⟩⟩⟩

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
