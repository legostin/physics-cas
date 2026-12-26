-- Whole-circle cap and witnesses for the compiled contrasts only.
-- Exposure bounds, construction of the rows and physical projections are external.
import PhysicsCAS.Tone

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (9348160556277 : ℝ) (3260478224465 : ℝ) (386026600000000 : ℝ) (486231432157 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (34001944084587 : ℝ) (49648020887969 : ℝ) (2550578650000000 : ℝ) (6079542871264 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (1350229085427817725000000/18699346221027180206179 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro A t hA left right s23 s26
  by_cases h0 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s23 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s26 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim1 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (54582465333695 : ℝ) (57559926474526 : ℝ) (4923856020000000 : ℝ) (633631451477 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (352361990793 : ℝ) (3558256937814 : ℝ) (194035190000000 : ℝ) (21968572480 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (92319248238817 : ℝ) (-32701561377486 : ℝ) (4702094300000000 : ℝ) (13903842888977 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (1350229085427817725000000/18699346221027180206179 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro A t hA left right s0 s8 s25
  by_cases h0 : t ≤ (4811/32768 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s25 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  by_cases h1 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 h1 s0 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l1 := (lt_of_not_ge h1).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l1 right s8 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim2 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (30767203527348 : ℝ) (21915849909545 : ℝ) (1935721250000000 : ℝ) (465740008468 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (686283771867 : ℝ) (5502879010099 : ℝ) (277985350000000 : ℝ) (92840002521 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (1350229085427817725000000/18699346221027180206179 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro A t hA left right s2 s12
  by_cases h0 : t ≤ (1/2 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s2 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s12 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim3 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (3578166324920 : ℝ) (3221860541856 : ℝ) (137831110000000 : ℝ) (50757144153 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (1350229085427817725000000/18699346221027180206179 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro A t hA left right s21
  exact ToneLaw.arc hA (by norm_num) (by norm_num) left right s21 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim4 : Prop :=
  ∀ A x y : ℝ, 0 ≤ A → x^2+y^2=1 →
    ToneLaw.Seen A (-57559926474526 : ℝ) (54582465333695 : ℝ) (4923856020000000 : ℝ) (633631451477 : ℝ) x y →
    ToneLaw.Seen A (-30767203527348 : ℝ) (-21915849909545 : ℝ) (1935721250000000 : ℝ) (465740008468 : ℝ) x y →
    ToneLaw.Seen A (-3558256937814 : ℝ) (352361990793 : ℝ) (194035190000000 : ℝ) (21968572480 : ℝ) x y →
    ToneLaw.Seen A (-686283771867 : ℝ) (-5502879010099 : ℝ) (277985350000000 : ℝ) (92840002521 : ℝ) x y →
    ToneLaw.Seen A (3221860541856 : ℝ) (-3578166324920 : ℝ) (137831110000000 : ℝ) (50757144153 : ℝ) x y →
    ToneLaw.Seen A (9348160556277 : ℝ) (3260478224465 : ℝ) (386026600000000 : ℝ) (486231432157 : ℝ) x y →
    ToneLaw.Seen A (32701561377486 : ℝ) (92319248238817 : ℝ) (4702094300000000 : ℝ) (13903842888977 : ℝ) x y →
    ToneLaw.Seen A (34001944084587 : ℝ) (49648020887969 : ℝ) (2550578650000000 : ℝ) (6079542871264 : ℝ) x y →
    A / (8990909627454849/1000000000000000 : ℝ) ≤ (450076361809272575000000000000000000000/56041377321914907757895535958277770657 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro A x y hA hc s0 s2 s8 s12 s21 s23 s25 s26
  rw [div_le_iff₀ (show 0 < (8990909627454849/1000000000000000 : ℝ) by norm_num)]
  rw [show (450076361809272575000000000000000000000/56041377321914907757895535958277770657 : ℝ)*(8990909627454849/1000000000000000 : ℝ) = (1350229085427817725000000/18699346221027180206179 : ℝ) by norm_num]
  rcases ToneLaw.circle hc with ⟨t,l,h,H|H|H|H⟩
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s23 s26
    exact check0 A t hA l h s23 s26
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s0 s8 s25
    exact check1 A t hA l h (ToneLaw.rot1 s0) (ToneLaw.rot1 s8) (ToneLaw.rot1 s25)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s2 s12
    exact check2 A t hA l h (ToneLaw.rot2 s2) (ToneLaw.rot2 s12)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s21
    exact check3 A t hA l h (ToneLaw.rot3 s21)

def claim5 : Prop :=
  (-315293696/1096887545 : ℝ)^2+(1050596103/1096887545 : ℝ)^2=1

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  0 ≤ (7142869418735665231043/515766867308549350000000 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (-57559926474526 : ℝ)*(-315293696/1096887545 : ℝ)+(54582465333695 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (4923856020000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(633631451477 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (-52188717510733 : ℝ)*(-315293696/1096887545 : ℝ)+(40266416692849 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (3782981870000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(4865834303166 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  (-30767203527348 : ℝ)*(-315293696/1096887545 : ℝ)+(-21915849909545 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (1935721250000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(465740008468 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (-28597758027406 : ℝ)*(-315293696/1096887545 : ℝ)+(12142343493323 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (1980251640000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(182191437770 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  (-25002926994131 : ℝ)*(-315293696/1096887545 : ℝ)+(29156344146143 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (2315883090000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(3059697153362 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  (-23182638687382 : ℝ)*(-315293696/1096887545 : ℝ)+(-2137758161739 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (1630045380000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(204882864030 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (-19729566219187 : ℝ)*(-315293696/1096887545 : ℝ)+(20398703696111 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (2025430930000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(1359537150274 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  (-12514299174388 : ℝ)*(-315293696/1096887545 : ℝ)+(11124768768232 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (1776723560000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(192468576567 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  (-3558256937814 : ℝ)*(-315293696/1096887545 : ℝ)+(352361990793 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (194035190000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(21968572480 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  (-2758075254945 : ℝ)*(-315293696/1096887545 : ℝ)+(-330900509015 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (838716560000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(50222859559 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  (-2549044635819 : ℝ)*(-315293696/1096887545 : ℝ)+(1299916554007 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (183621410000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(141617143698 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  (-2034117141191 : ℝ)*(-315293696/1096887545 : ℝ)+(3396157477023 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (302441490000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(358097143882 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  (-686283771867 : ℝ)*(-315293696/1096887545 : ℝ)+(-5502879010099 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (277985350000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(92840002521 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  (-563642657783 : ℝ)*(-315293696/1096887545 : ℝ)+(-651936161320 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (72272835000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(11660000261 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  (-311070290647 : ℝ)*(-315293696/1096887545 : ℝ)+(376947666411 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (31731330000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(30422857274 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  (-11959271823 : ℝ)*(-315293696/1096887545 : ℝ)+(-205403061937 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (78771860000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(4588571653 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  (0 : ℝ)*(-315293696/1096887545 : ℝ)+(0 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (700710000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(3598571431 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  (11959271823 : ℝ)*(-315293696/1096887545 : ℝ)+(205403061937 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (78672880000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(4588571653 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  (1077903518910 : ℝ)*(-315293696/1096887545 : ℝ)+(-1435246643553 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (106237380000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(20774286257 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  (1491200195074 : ℝ)*(-315293696/1096887545 : ℝ)+(10040733647715 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (766091715000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(437163573820 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

def claim27 : Prop :=
  (2758075254945 : ℝ)*(-315293696/1096887545 : ℝ)+(330900509015 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (719782240000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(50222859559 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  norm_num

def claim28 : Prop :=
  (3221860541856 : ℝ)*(-315293696/1096887545 : ℝ)+(-3578166324920 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (137831110000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(50757144153 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  (8588330103575 : ℝ)*(-315293696/1096887545 : ℝ)+(16788642004482 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (1532818050000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(224400005270 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  norm_num

def claim30 : Prop :=
  (9348160556277 : ℝ)*(-315293696/1096887545 : ℝ)+(3260478224465 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (386026600000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(486231432157 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  (17558744307183 : ℝ)*(-315293696/1096887545 : ℝ)+(1893414331219 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (1043072600000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(216008577455 : ℝ)

private theorem check31 : claim31 := by
  unfold claim31
  norm_num

def claim32 : Prop :=
  (32701561377486 : ℝ)*(-315293696/1096887545 : ℝ)+(92319248238817 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (4702094300000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(13903842888977 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  norm_num

def claim33 : Prop :=
  (34001944084587 : ℝ)*(-315293696/1096887545 : ℝ)+(49648020887969 : ℝ)*(1050596103/1096887545 : ℝ) ≤ (2550578650000000 : ℝ)*(7142869418735665231043/515766867308549350000000 : ℝ)+(6079542871264 : ℝ)

private theorem check33 : claim33 := by
  unfold claim33
  norm_num

def claim34 : Prop :=
  (-7921664/17712305 : ℝ)^2+(15842127/17712305 : ℝ)^2=1

private theorem check34 : claim34 := by
  unfold claim34
  norm_num

def claim35 : Prop :=
  0 ≤ (142831516534183847911/8203925526884490000000 : ℝ)

private theorem check35 : claim35 := by
  unfold claim35
  norm_num

def claim36 : Prop :=
  (-57559926474526 : ℝ)*(-7921664/17712305 : ℝ)+(54582465333695 : ℝ)*(15842127/17712305 : ℝ) ≤ (4923856020000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-633631451477 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  norm_num

def claim37 : Prop :=
  (-52188717510733 : ℝ)*(-7921664/17712305 : ℝ)+(40266416692849 : ℝ)*(15842127/17712305 : ℝ) ≤ (3782981870000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-4865834303166 : ℝ)

private theorem check37 : claim37 := by
  unfold claim37
  norm_num

def claim38 : Prop :=
  (-30767203527348 : ℝ)*(-7921664/17712305 : ℝ)+(-21915849909545 : ℝ)*(15842127/17712305 : ℝ) ≤ (1935721250000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-465740008468 : ℝ)

private theorem check38 : claim38 := by
  unfold claim38
  norm_num

def claim39 : Prop :=
  (-28597758027406 : ℝ)*(-7921664/17712305 : ℝ)+(12142343493323 : ℝ)*(15842127/17712305 : ℝ) ≤ (1980251640000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-182191437770 : ℝ)

private theorem check39 : claim39 := by
  unfold claim39
  norm_num

def claim40 : Prop :=
  (-25002926994131 : ℝ)*(-7921664/17712305 : ℝ)+(29156344146143 : ℝ)*(15842127/17712305 : ℝ) ≤ (2315883090000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-3059697153362 : ℝ)

private theorem check40 : claim40 := by
  unfold claim40
  norm_num

def claim41 : Prop :=
  (-23182638687382 : ℝ)*(-7921664/17712305 : ℝ)+(-2137758161739 : ℝ)*(15842127/17712305 : ℝ) ≤ (1630045380000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-204882864030 : ℝ)

private theorem check41 : claim41 := by
  unfold claim41
  norm_num

def claim42 : Prop :=
  (-19729566219187 : ℝ)*(-7921664/17712305 : ℝ)+(20398703696111 : ℝ)*(15842127/17712305 : ℝ) ≤ (2025430930000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-1359537150274 : ℝ)

private theorem check42 : claim42 := by
  unfold claim42
  norm_num

def claim43 : Prop :=
  (-12514299174388 : ℝ)*(-7921664/17712305 : ℝ)+(11124768768232 : ℝ)*(15842127/17712305 : ℝ) ≤ (1776723560000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-192468576567 : ℝ)

private theorem check43 : claim43 := by
  unfold claim43
  norm_num

def claim44 : Prop :=
  (-3558256937814 : ℝ)*(-7921664/17712305 : ℝ)+(352361990793 : ℝ)*(15842127/17712305 : ℝ) ≤ (194035190000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-21968572480 : ℝ)

private theorem check44 : claim44 := by
  unfold claim44
  norm_num

def claim45 : Prop :=
  (-2758075254945 : ℝ)*(-7921664/17712305 : ℝ)+(-330900509015 : ℝ)*(15842127/17712305 : ℝ) ≤ (838716560000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-50222859559 : ℝ)

private theorem check45 : claim45 := by
  unfold claim45
  norm_num

def claim46 : Prop :=
  (-2549044635819 : ℝ)*(-7921664/17712305 : ℝ)+(1299916554007 : ℝ)*(15842127/17712305 : ℝ) ≤ (183621410000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-141617143698 : ℝ)

private theorem check46 : claim46 := by
  unfold claim46
  norm_num

def claim47 : Prop :=
  (-2034117141191 : ℝ)*(-7921664/17712305 : ℝ)+(3396157477023 : ℝ)*(15842127/17712305 : ℝ) ≤ (302441490000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-358097143882 : ℝ)

private theorem check47 : claim47 := by
  unfold claim47
  norm_num

def claim48 : Prop :=
  (-686283771867 : ℝ)*(-7921664/17712305 : ℝ)+(-5502879010099 : ℝ)*(15842127/17712305 : ℝ) ≤ (277985350000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-92840002521 : ℝ)

private theorem check48 : claim48 := by
  unfold claim48
  norm_num

def claim49 : Prop :=
  (-563642657783 : ℝ)*(-7921664/17712305 : ℝ)+(-651936161320 : ℝ)*(15842127/17712305 : ℝ) ≤ (72272835000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-11660000261 : ℝ)

private theorem check49 : claim49 := by
  unfold claim49
  norm_num

def claim50 : Prop :=
  (-311070290647 : ℝ)*(-7921664/17712305 : ℝ)+(376947666411 : ℝ)*(15842127/17712305 : ℝ) ≤ (31731330000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-30422857274 : ℝ)

private theorem check50 : claim50 := by
  unfold claim50
  norm_num

def claim51 : Prop :=
  (-11959271823 : ℝ)*(-7921664/17712305 : ℝ)+(-205403061937 : ℝ)*(15842127/17712305 : ℝ) ≤ (78771860000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-4588571653 : ℝ)

private theorem check51 : claim51 := by
  unfold claim51
  norm_num

def claim52 : Prop :=
  (0 : ℝ)*(-7921664/17712305 : ℝ)+(0 : ℝ)*(15842127/17712305 : ℝ) ≤ (700710000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-3598571431 : ℝ)

private theorem check52 : claim52 := by
  unfold claim52
  norm_num

def claim53 : Prop :=
  (11959271823 : ℝ)*(-7921664/17712305 : ℝ)+(205403061937 : ℝ)*(15842127/17712305 : ℝ) ≤ (78672880000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-4588571653 : ℝ)

private theorem check53 : claim53 := by
  unfold claim53
  norm_num

def claim54 : Prop :=
  (1077903518910 : ℝ)*(-7921664/17712305 : ℝ)+(-1435246643553 : ℝ)*(15842127/17712305 : ℝ) ≤ (106237380000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-20774286257 : ℝ)

private theorem check54 : claim54 := by
  unfold claim54
  norm_num

def claim55 : Prop :=
  (1491200195074 : ℝ)*(-7921664/17712305 : ℝ)+(10040733647715 : ℝ)*(15842127/17712305 : ℝ) ≤ (766091715000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-437163573820 : ℝ)

private theorem check55 : claim55 := by
  unfold claim55
  norm_num

def claim56 : Prop :=
  (2758075254945 : ℝ)*(-7921664/17712305 : ℝ)+(330900509015 : ℝ)*(15842127/17712305 : ℝ) ≤ (719782240000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-50222859559 : ℝ)

private theorem check56 : claim56 := by
  unfold claim56
  norm_num

def claim57 : Prop :=
  (3221860541856 : ℝ)*(-7921664/17712305 : ℝ)+(-3578166324920 : ℝ)*(15842127/17712305 : ℝ) ≤ (137831110000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-50757144153 : ℝ)

private theorem check57 : claim57 := by
  unfold claim57
  norm_num

def claim58 : Prop :=
  (8588330103575 : ℝ)*(-7921664/17712305 : ℝ)+(16788642004482 : ℝ)*(15842127/17712305 : ℝ) ≤ (1532818050000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-224400005270 : ℝ)

private theorem check58 : claim58 := by
  unfold claim58
  norm_num

def claim59 : Prop :=
  (9348160556277 : ℝ)*(-7921664/17712305 : ℝ)+(3260478224465 : ℝ)*(15842127/17712305 : ℝ) ≤ (386026600000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-486231432157 : ℝ)

private theorem check59 : claim59 := by
  unfold claim59
  norm_num

def claim60 : Prop :=
  (17558744307183 : ℝ)*(-7921664/17712305 : ℝ)+(1893414331219 : ℝ)*(15842127/17712305 : ℝ) ≤ (1043072600000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-216008577455 : ℝ)

private theorem check60 : claim60 := by
  unfold claim60
  norm_num

def claim61 : Prop :=
  (32701561377486 : ℝ)*(-7921664/17712305 : ℝ)+(92319248238817 : ℝ)*(15842127/17712305 : ℝ) ≤ (4702094300000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-13903842888977 : ℝ)

private theorem check61 : claim61 := by
  unfold claim61
  norm_num

def claim62 : Prop :=
  (34001944084587 : ℝ)*(-7921664/17712305 : ℝ)+(49648020887969 : ℝ)*(15842127/17712305 : ℝ) ≤ (2550578650000000 : ℝ)*(142831516534183847911/8203925526884490000000 : ℝ)+(-6079542871264 : ℝ)

private theorem check62 : claim62 := by
  unfold claim62
  norm_num

theorem constraints : (((((claim0 ∧ (claim1 ∧ claim2)) ∧ ((claim3 ∧ claim4) ∧ (claim5 ∧ claim6))) ∧ (((claim7 ∧ claim8) ∧ (claim9 ∧ claim10)) ∧ ((claim11 ∧ claim12) ∧ (claim13 ∧ claim14)))) ∧ ((((claim15 ∧ claim16) ∧ (claim17 ∧ claim18)) ∧ ((claim19 ∧ claim20) ∧ (claim21 ∧ claim22))) ∧ (((claim23 ∧ claim24) ∧ (claim25 ∧ claim26)) ∧ ((claim27 ∧ claim28) ∧ (claim29 ∧ claim30))))) ∧ (((((claim31 ∧ claim32) ∧ (claim33 ∧ claim34)) ∧ ((claim35 ∧ claim36) ∧ (claim37 ∧ claim38))) ∧ (((claim39 ∧ claim40) ∧ (claim41 ∧ claim42)) ∧ ((claim43 ∧ claim44) ∧ (claim45 ∧ claim46)))) ∧ ((((claim47 ∧ claim48) ∧ (claim49 ∧ claim50)) ∧ ((claim51 ∧ claim52) ∧ (claim53 ∧ claim54))) ∧ (((claim55 ∧ claim56) ∧ (claim57 ∧ claim58)) ∧ ((claim59 ∧ claim60) ∧ (claim61 ∧ claim62)))))) :=
  ⟨⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨⟨check3, check4⟩, ⟨check5, check6⟩⟩⟩, ⟨⟨⟨check7, check8⟩, ⟨check9, check10⟩⟩, ⟨⟨check11, check12⟩, ⟨check13, check14⟩⟩⟩⟩, ⟨⟨⟨⟨check15, check16⟩, ⟨check17, check18⟩⟩, ⟨⟨check19, check20⟩, ⟨check21, check22⟩⟩⟩, ⟨⟨⟨check23, check24⟩, ⟨check25, check26⟩⟩, ⟨⟨check27, check28⟩, ⟨check29, check30⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check31, check32⟩, ⟨check33, check34⟩⟩, ⟨⟨check35, check36⟩, ⟨check37, check38⟩⟩⟩, ⟨⟨⟨check39, check40⟩, ⟨check41, check42⟩⟩, ⟨⟨check43, check44⟩, ⟨check45, check46⟩⟩⟩⟩, ⟨⟨⟨⟨check47, check48⟩, ⟨check49, check50⟩⟩, ⟨⟨check51, check52⟩, ⟨check53, check54⟩⟩⟩, ⟨⟨⟨check55, check56⟩, ⟨check57, check58⟩⟩, ⟨⟨check59, check60⟩, ⟨check61, check62⟩⟩⟩⟩⟩⟩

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
