-- Whole-circle cap and witnesses for the compiled contrasts only.
-- Exposure bounds, construction of the rows and physical projections are external.
import PhysicsCAS.Tone

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (6665926679411 : ℝ) (36292244655448 : ℝ) (4757866310000000 : ℝ) (992168580277 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (14942315374873 : ℝ) (12234669095356 : ℝ) (2192923980000000 : ℝ) (73055719357 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (2107241594031800230000000/13089620157619625349167 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro A t hA left right s23 s25
  by_cases h0 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s25 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s23 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim1 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (71610546747234 : ℝ) (144740663867324 : ℝ) (24876862070000000 : ℝ) (4769757185511 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (125361369707188 : ℝ) (104754384597913 : ℝ) (24563514420000000 : ℝ) (5686795759432 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (-3975270337264 : ℝ) (46392389188661 : ℝ) (6551018540000000 : ℝ) (301887155014 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (2610003120967 : ℝ) (6114821094642 : ℝ) (1039259420000000 : ℝ) (52784287313 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (4289043226837 : ℝ) (668165998516 : ℝ) (604102265000000 : ℝ) (11149286863 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (2107241594031800230000000/13089620157619625349167 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro A t hA left right s0 s2 s4 s9 s13
  by_cases h0 : t ≤ (1/4 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s13 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  by_cases h1 : t ≤ (4195/8192 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 h1 s2 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l1 := (lt_of_not_ge h1).le
  by_cases h2 : t ≤ (9/16 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) l1 h2 s0 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l2 := (lt_of_not_ge h2).le
  by_cases h3 : t ≤ (3/4 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) l2 h3 s9 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l3 := (lt_of_not_ge h3).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l3 right s4 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim2 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (46392389188661 : ℝ) (3975270337264 : ℝ) (6551018540000000 : ℝ) (301887155014 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (13814972296186 : ℝ) (19282475357538 : ℝ) (2515277480000000 : ℝ) (517094291249 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (2107241594031800230000000/13089620157619625349167 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro A t hA left right s4 s7
  by_cases h0 : t ≤ (1/4 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s4 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s7 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim3 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (15872880809770 : ℝ) (9821764780940 : ℝ) (1744437930000000 : ℝ) (107548575819 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (11122061009223 : ℝ) (67538855768845 : ℝ) (6424947330000000 : ℝ) (222828589660 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (2107241594031800230000000/13089620157619625349167 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro A t hA left right s24 s27
  by_cases h0 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s24 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s27 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim4 : Prop :=
  ∀ A x y : ℝ, 0 ≤ A → x^2+y^2=1 →
    ToneLaw.Seen A (-144740663867324 : ℝ) (71610546747234 : ℝ) (24876862070000000 : ℝ) (4769757185511 : ℝ) x y →
    ToneLaw.Seen A (-104754384597913 : ℝ) (125361369707188 : ℝ) (24563514420000000 : ℝ) (5686795759432 : ℝ) x y →
    ToneLaw.Seen A (-46392389188661 : ℝ) (-3975270337264 : ℝ) (6551018540000000 : ℝ) (301887155014 : ℝ) x y →
    ToneLaw.Seen A (-13814972296186 : ℝ) (-19282475357538 : ℝ) (2515277480000000 : ℝ) (517094291249 : ℝ) x y →
    ToneLaw.Seen A (-6114821094642 : ℝ) (2610003120967 : ℝ) (1039259420000000 : ℝ) (52784287313 : ℝ) x y →
    ToneLaw.Seen A (-668165998516 : ℝ) (4289043226837 : ℝ) (604102265000000 : ℝ) (11149286863 : ℝ) x y →
    ToneLaw.Seen A (6665926679411 : ℝ) (36292244655448 : ℝ) (4757866310000000 : ℝ) (992168580277 : ℝ) x y →
    ToneLaw.Seen A (9821764780940 : ℝ) (-15872880809770 : ℝ) (1744437930000000 : ℝ) (107548575819 : ℝ) x y →
    ToneLaw.Seen A (14942315374873 : ℝ) (12234669095356 : ℝ) (2192923980000000 : ℝ) (73055719357 : ℝ) x y →
    ToneLaw.Seen A (67538855768845 : ℝ) (-11122061009223 : ℝ) (6424947330000000 : ℝ) (222828589660 : ℝ) x y →
    A / (8990909627454849/1000000000000000 : ℝ) ≤ (2107241594031800230000000000000000000000/117687591894869347595031945701152260783 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro A x y hA hc s0 s2 s4 s7 s9 s13 s23 s24 s25 s27
  rw [div_le_iff₀ (show 0 < (8990909627454849/1000000000000000 : ℝ) by norm_num)]
  rw [show (2107241594031800230000000000000000000000/117687591894869347595031945701152260783 : ℝ)*(8990909627454849/1000000000000000 : ℝ) = (2107241594031800230000000/13089620157619625349167 : ℝ) by norm_num]
  rcases ToneLaw.circle hc with ⟨t,l,h,H|H|H|H⟩
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s23 s25
    exact check0 A t hA l h s23 s25
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s0 s2 s4 s9 s13
    exact check1 A t hA l h (ToneLaw.rot1 s0) (ToneLaw.rot1 s2) (ToneLaw.rot1 s4) (ToneLaw.rot1 s9) (ToneLaw.rot1 s13)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s4 s7
    exact check2 A t hA l h (ToneLaw.rot2 s4) (ToneLaw.rot2 s7)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s24 s27
    exact check3 A t hA l h (ToneLaw.rot3 s24) (ToneLaw.rot3 s27)

def claim5 : Prop :=
  (-68730880/84706889 : ℝ)^2+(49510839/84706889 : ℝ)^2=1

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  0 ≤ (3231224213126297934281/520174722356209845000000 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (-144740663867324 : ℝ)*(-68730880/84706889 : ℝ)+(71610546747234 : ℝ)*(49510839/84706889 : ℝ) ≤ (24876862070000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(4769757185511 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (-114683810002621 : ℝ)*(-68730880/84706889 : ℝ)+(23450453451281 : ℝ)*(49510839/84706889 : ℝ) ≤ (16463965450000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(10915928615794 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  (-104754384597913 : ℝ)*(-68730880/84706889 : ℝ)+(125361369707188 : ℝ)*(49510839/84706889 : ℝ) ≤ (24563514420000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(5686795759432 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (-96639680103853 : ℝ)*(-68730880/84706889 : ℝ)+(132808038558006 : ℝ)*(49510839/84706889 : ℝ) ≤ (24460511740000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(4390901472162 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  (-46392389188661 : ℝ)*(-68730880/84706889 : ℝ)+(-3975270337264 : ℝ)*(49510839/84706889 : ℝ) ≤ (6551018540000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(301887155014 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  (-38191484013446 : ℝ)*(-68730880/84706889 : ℝ)+(55856331751584 : ℝ)*(49510839/84706889 : ℝ) ≤ (10862194980000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(261564302761 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (-26178844394576 : ℝ)*(-68730880/84706889 : ℝ)+(10580634591686 : ℝ)*(49510839/84706889 : ℝ) ≤ (4268112350000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(1371071437039 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  (-13814972296186 : ℝ)*(-68730880/84706889 : ℝ)+(-19282475357538 : ℝ)*(49510839/84706889 : ℝ) ≤ (2515277480000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(517094291249 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  (-7398959287834 : ℝ)*(-68730880/84706889 : ℝ)+(8167152237178 : ℝ)*(49510839/84706889 : ℝ) ≤ (1736692830000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(44974288461 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  (-6114821094642 : ℝ)*(-68730880/84706889 : ℝ)+(2610003120967 : ℝ)*(49510839/84706889 : ℝ) ≤ (1039259420000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(52784287313 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  (-3779970733739 : ℝ)*(-68730880/84706889 : ℝ)+(-2579348196906 : ℝ)*(49510839/84706889 : ℝ) ≤ (1137347510000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(33031431008 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  (-1363102665693 : ℝ)*(-68730880/84706889 : ℝ)+(31046009032168 : ℝ)*(49510839/84706889 : ℝ) ≤ (6093033570000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(895447152124 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  (-1020869767630 : ℝ)*(-68730880/84706889 : ℝ)+(798543284054 : ℝ)*(49510839/84706889 : ℝ) ≤ (287969580000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(13341429283 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  (-668165998516 : ℝ)*(-68730880/84706889 : ℝ)+(4289043226837 : ℝ)*(49510839/84706889 : ℝ) ≤ (604102265000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(11149286863 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  (-222268872529 : ℝ)*(-68730880/84706889 : ℝ)+(-6508292297 : ℝ)*(49510839/84706889 : ℝ) ≤ (470846840000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(7008572104 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  (-54667126648 : ℝ)*(-68730880/84706889 : ℝ)+(-688406254281 : ℝ)*(49510839/84706889 : ℝ) ≤ (88931090000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(18102857347 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  (-51945232210 : ℝ)*(-68730880/84706889 : ℝ)+(-1034759308356 : ℝ)*(49510839/84706889 : ℝ) ≤ (136432000000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(7095000321 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  (-46727244293 : ℝ)*(-68730880/84706889 : ℝ)+(1203297270617 : ℝ)*(49510839/84706889 : ℝ) ≤ (1147501090000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(12838572874 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  (0 : ℝ)*(-68730880/84706889 : ℝ)+(0 : ℝ)*(49510839/84706889 : ℝ) ≤ (1167850000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(1799285717 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  (46727244293 : ℝ)*(-68730880/84706889 : ℝ)+(-1203297270617 : ℝ)*(49510839/84706889 : ℝ) ≤ (1194090010000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(12838572874 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

def claim27 : Prop :=
  (222268872529 : ℝ)*(-68730880/84706889 : ℝ)+(6508292297 : ℝ)*(49510839/84706889 : ℝ) ≤ (330133860000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(7008572104 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  norm_num

def claim28 : Prop :=
  (1232209106381 : ℝ)*(-68730880/84706889 : ℝ)+(1307300218104 : ℝ)*(49510839/84706889 : ℝ) ≤ (197665005000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(36991429031 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  (1487384756671 : ℝ)*(-68730880/84706889 : ℝ)+(140245451871 : ℝ)*(49510839/84706889 : ℝ) ≤ (251237230000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(10921429151 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  norm_num

def claim30 : Prop :=
  (6665926679411 : ℝ)*(-68730880/84706889 : ℝ)+(36292244655448 : ℝ)*(49510839/84706889 : ℝ) ≤ (4757866310000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(992168580277 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  (9821764780940 : ℝ)*(-68730880/84706889 : ℝ)+(-15872880809770 : ℝ)*(49510839/84706889 : ℝ) ≤ (1744437930000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(107548575819 : ℝ)

private theorem check31 : claim31 := by
  unfold claim31
  norm_num

def claim32 : Prop :=
  (14942315374873 : ℝ)*(-68730880/84706889 : ℝ)+(12234669095356 : ℝ)*(49510839/84706889 : ℝ) ≤ (2192923980000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(73055719357 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  norm_num

def claim33 : Prop :=
  (17091939975742 : ℝ)*(-68730880/84706889 : ℝ)+(-10496032912469 : ℝ)*(49510839/84706889 : ℝ) ≤ (3229657660000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(171427150059 : ℝ)

private theorem check33 : claim33 := by
  unfold claim33
  norm_num

def claim34 : Prop :=
  (67538855768845 : ℝ)*(-68730880/84706889 : ℝ)+(-11122061009223 : ℝ)*(49510839/84706889 : ℝ) ≤ (6424947330000000 : ℝ)*(3231224213126297934281/520174722356209845000000 : ℝ)+(222828589660 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  norm_num

def claim35 : Prop :=
  (-940032/1259257 : ℝ)^2+(837895/1259257 : ℝ)^2=1

private theorem check35 : claim35 := by
  unfold claim35
  norm_num

def claim36 : Prop :=
  0 ≤ (421346551801569409/61863554955971880000 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  norm_num

def claim37 : Prop :=
  (-144740663867324 : ℝ)*(-940032/1259257 : ℝ)+(71610546747234 : ℝ)*(837895/1259257 : ℝ) ≤ (24876862070000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-4769757185511 : ℝ)

private theorem check37 : claim37 := by
  unfold claim37
  norm_num

def claim38 : Prop :=
  (-114683810002621 : ℝ)*(-940032/1259257 : ℝ)+(23450453451281 : ℝ)*(837895/1259257 : ℝ) ≤ (16463965450000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-10915928615794 : ℝ)

private theorem check38 : claim38 := by
  unfold claim38
  norm_num

def claim39 : Prop :=
  (-104754384597913 : ℝ)*(-940032/1259257 : ℝ)+(125361369707188 : ℝ)*(837895/1259257 : ℝ) ≤ (24563514420000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-5686795759432 : ℝ)

private theorem check39 : claim39 := by
  unfold claim39
  norm_num

def claim40 : Prop :=
  (-96639680103853 : ℝ)*(-940032/1259257 : ℝ)+(132808038558006 : ℝ)*(837895/1259257 : ℝ) ≤ (24460511740000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-4390901472162 : ℝ)

private theorem check40 : claim40 := by
  unfold claim40
  norm_num

def claim41 : Prop :=
  (-46392389188661 : ℝ)*(-940032/1259257 : ℝ)+(-3975270337264 : ℝ)*(837895/1259257 : ℝ) ≤ (6551018540000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-301887155014 : ℝ)

private theorem check41 : claim41 := by
  unfold claim41
  norm_num

def claim42 : Prop :=
  (-38191484013446 : ℝ)*(-940032/1259257 : ℝ)+(55856331751584 : ℝ)*(837895/1259257 : ℝ) ≤ (10862194980000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-261564302761 : ℝ)

private theorem check42 : claim42 := by
  unfold claim42
  norm_num

def claim43 : Prop :=
  (-26178844394576 : ℝ)*(-940032/1259257 : ℝ)+(10580634591686 : ℝ)*(837895/1259257 : ℝ) ≤ (4268112350000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-1371071437039 : ℝ)

private theorem check43 : claim43 := by
  unfold claim43
  norm_num

def claim44 : Prop :=
  (-13814972296186 : ℝ)*(-940032/1259257 : ℝ)+(-19282475357538 : ℝ)*(837895/1259257 : ℝ) ≤ (2515277480000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-517094291249 : ℝ)

private theorem check44 : claim44 := by
  unfold claim44
  norm_num

def claim45 : Prop :=
  (-7398959287834 : ℝ)*(-940032/1259257 : ℝ)+(8167152237178 : ℝ)*(837895/1259257 : ℝ) ≤ (1736692830000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-44974288461 : ℝ)

private theorem check45 : claim45 := by
  unfold claim45
  norm_num

def claim46 : Prop :=
  (-6114821094642 : ℝ)*(-940032/1259257 : ℝ)+(2610003120967 : ℝ)*(837895/1259257 : ℝ) ≤ (1039259420000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-52784287313 : ℝ)

private theorem check46 : claim46 := by
  unfold claim46
  norm_num

def claim47 : Prop :=
  (-3779970733739 : ℝ)*(-940032/1259257 : ℝ)+(-2579348196906 : ℝ)*(837895/1259257 : ℝ) ≤ (1137347510000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-33031431008 : ℝ)

private theorem check47 : claim47 := by
  unfold claim47
  norm_num

def claim48 : Prop :=
  (-1363102665693 : ℝ)*(-940032/1259257 : ℝ)+(31046009032168 : ℝ)*(837895/1259257 : ℝ) ≤ (6093033570000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-895447152124 : ℝ)

private theorem check48 : claim48 := by
  unfold claim48
  norm_num

def claim49 : Prop :=
  (-1020869767630 : ℝ)*(-940032/1259257 : ℝ)+(798543284054 : ℝ)*(837895/1259257 : ℝ) ≤ (287969580000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-13341429283 : ℝ)

private theorem check49 : claim49 := by
  unfold claim49
  norm_num

def claim50 : Prop :=
  (-668165998516 : ℝ)*(-940032/1259257 : ℝ)+(4289043226837 : ℝ)*(837895/1259257 : ℝ) ≤ (604102265000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-11149286863 : ℝ)

private theorem check50 : claim50 := by
  unfold claim50
  norm_num

def claim51 : Prop :=
  (-222268872529 : ℝ)*(-940032/1259257 : ℝ)+(-6508292297 : ℝ)*(837895/1259257 : ℝ) ≤ (470846840000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-7008572104 : ℝ)

private theorem check51 : claim51 := by
  unfold claim51
  norm_num

def claim52 : Prop :=
  (-54667126648 : ℝ)*(-940032/1259257 : ℝ)+(-688406254281 : ℝ)*(837895/1259257 : ℝ) ≤ (88931090000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-18102857347 : ℝ)

private theorem check52 : claim52 := by
  unfold claim52
  norm_num

def claim53 : Prop :=
  (-51945232210 : ℝ)*(-940032/1259257 : ℝ)+(-1034759308356 : ℝ)*(837895/1259257 : ℝ) ≤ (136432000000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-7095000321 : ℝ)

private theorem check53 : claim53 := by
  unfold claim53
  norm_num

def claim54 : Prop :=
  (-46727244293 : ℝ)*(-940032/1259257 : ℝ)+(1203297270617 : ℝ)*(837895/1259257 : ℝ) ≤ (1147501090000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-12838572874 : ℝ)

private theorem check54 : claim54 := by
  unfold claim54
  norm_num

def claim55 : Prop :=
  (0 : ℝ)*(-940032/1259257 : ℝ)+(0 : ℝ)*(837895/1259257 : ℝ) ≤ (1167850000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-1799285717 : ℝ)

private theorem check55 : claim55 := by
  unfold claim55
  norm_num

def claim56 : Prop :=
  (46727244293 : ℝ)*(-940032/1259257 : ℝ)+(-1203297270617 : ℝ)*(837895/1259257 : ℝ) ≤ (1194090010000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-12838572874 : ℝ)

private theorem check56 : claim56 := by
  unfold claim56
  norm_num

def claim57 : Prop :=
  (222268872529 : ℝ)*(-940032/1259257 : ℝ)+(6508292297 : ℝ)*(837895/1259257 : ℝ) ≤ (330133860000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-7008572104 : ℝ)

private theorem check57 : claim57 := by
  unfold claim57
  norm_num

def claim58 : Prop :=
  (1232209106381 : ℝ)*(-940032/1259257 : ℝ)+(1307300218104 : ℝ)*(837895/1259257 : ℝ) ≤ (197665005000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-36991429031 : ℝ)

private theorem check58 : claim58 := by
  unfold claim58
  norm_num

def claim59 : Prop :=
  (1487384756671 : ℝ)*(-940032/1259257 : ℝ)+(140245451871 : ℝ)*(837895/1259257 : ℝ) ≤ (251237230000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-10921429151 : ℝ)

private theorem check59 : claim59 := by
  unfold claim59
  norm_num

def claim60 : Prop :=
  (6665926679411 : ℝ)*(-940032/1259257 : ℝ)+(36292244655448 : ℝ)*(837895/1259257 : ℝ) ≤ (4757866310000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-992168580277 : ℝ)

private theorem check60 : claim60 := by
  unfold claim60
  norm_num

def claim61 : Prop :=
  (9821764780940 : ℝ)*(-940032/1259257 : ℝ)+(-15872880809770 : ℝ)*(837895/1259257 : ℝ) ≤ (1744437930000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-107548575819 : ℝ)

private theorem check61 : claim61 := by
  unfold claim61
  norm_num

def claim62 : Prop :=
  (14942315374873 : ℝ)*(-940032/1259257 : ℝ)+(12234669095356 : ℝ)*(837895/1259257 : ℝ) ≤ (2192923980000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-73055719357 : ℝ)

private theorem check62 : claim62 := by
  unfold claim62
  norm_num

def claim63 : Prop :=
  (17091939975742 : ℝ)*(-940032/1259257 : ℝ)+(-10496032912469 : ℝ)*(837895/1259257 : ℝ) ≤ (3229657660000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-171427150059 : ℝ)

private theorem check63 : claim63 := by
  unfold claim63
  norm_num

def claim64 : Prop :=
  (67538855768845 : ℝ)*(-940032/1259257 : ℝ)+(-11122061009223 : ℝ)*(837895/1259257 : ℝ) ≤ (6424947330000000 : ℝ)*(421346551801569409/61863554955971880000 : ℝ)+(-222828589660 : ℝ)

private theorem check64 : claim64 := by
  unfold claim64
  norm_num

theorem constraints : ((((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ claim7))) ∧ (((claim8 ∧ claim9) ∧ (claim10 ∧ claim11)) ∧ ((claim12 ∧ claim13) ∧ (claim14 ∧ claim15)))) ∧ ((((claim16 ∧ claim17) ∧ (claim18 ∧ claim19)) ∧ ((claim20 ∧ claim21) ∧ (claim22 ∧ claim23))) ∧ (((claim24 ∧ claim25) ∧ (claim26 ∧ claim27)) ∧ ((claim28 ∧ claim29) ∧ (claim30 ∧ claim31))))) ∧ (((((claim32 ∧ claim33) ∧ (claim34 ∧ claim35)) ∧ ((claim36 ∧ claim37) ∧ (claim38 ∧ claim39))) ∧ (((claim40 ∧ claim41) ∧ (claim42 ∧ claim43)) ∧ ((claim44 ∧ claim45) ∧ (claim46 ∧ claim47)))) ∧ ((((claim48 ∧ claim49) ∧ (claim50 ∧ claim51)) ∧ ((claim52 ∧ claim53) ∧ (claim54 ∧ claim55))) ∧ (((claim56 ∧ claim57) ∧ (claim58 ∧ claim59)) ∧ ((claim60 ∧ claim61) ∧ (claim62 ∧ (claim63 ∧ claim64))))))) :=
  ⟨⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, check7⟩⟩⟩, ⟨⟨⟨check8, check9⟩, ⟨check10, check11⟩⟩, ⟨⟨check12, check13⟩, ⟨check14, check15⟩⟩⟩⟩, ⟨⟨⟨⟨check16, check17⟩, ⟨check18, check19⟩⟩, ⟨⟨check20, check21⟩, ⟨check22, check23⟩⟩⟩, ⟨⟨⟨check24, check25⟩, ⟨check26, check27⟩⟩, ⟨⟨check28, check29⟩, ⟨check30, check31⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check32, check33⟩, ⟨check34, check35⟩⟩, ⟨⟨check36, check37⟩, ⟨check38, check39⟩⟩⟩, ⟨⟨⟨check40, check41⟩, ⟨check42, check43⟩⟩, ⟨⟨check44, check45⟩, ⟨check46, check47⟩⟩⟩⟩, ⟨⟨⟨⟨check48, check49⟩, ⟨check50, check51⟩⟩, ⟨⟨check52, check53⟩, ⟨check54, check55⟩⟩⟩, ⟨⟨⟨check56, check57⟩, ⟨check58, check59⟩⟩, ⟨⟨check60, check61⟩, ⟨check62, ⟨check63, check64⟩⟩⟩⟩⟩⟩⟩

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
