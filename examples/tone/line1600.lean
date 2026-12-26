-- Whole-circle cap and witnesses for the compiled contrasts only.
-- Exposure bounds, construction of the rows and physical projections are external.
import PhysicsCAS.Tone

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (-23137919136155 : ℝ) (17531020223319 : ℝ) (3489292400000000 : ℝ) (1040737521908 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (3387288011800 : ℝ) (1813048011085 : ℝ) (1063663460000000 : ℝ) (161821790241 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (6452003529993475100000000/14878753923320621321011 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro A t hA left right s1 s10
  by_cases h0 : t ≤ (3/4 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s10 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s1 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim1 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (17531020223319 : ℝ) (23137919136155 : ℝ) (3489292400000000 : ℝ) (1040737521908 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (6452003529993475100000000/14878753923320621321011 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro A t hA left right s1
  exact ToneLaw.arc hA (by norm_num) (by norm_num) left right s1 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim2 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (5151063086037 : ℝ) (1820467591804 : ℝ) (1222570510000000 : ℝ) (45001793943 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (-12578180408835 : ℝ) (11981154364351 : ℝ) (3637131580000000 : ℝ) (676280026344 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (6452003529993475100000000/14878753923320621321011 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro A t hA left right s3 s13
  by_cases h0 : t ≤ (26461/32768 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s3 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s13 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim3 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (11981154364351 : ℝ) (12578180408835 : ℝ) (3637131580000000 : ℝ) (676280026344 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (6452003529993475100000000/14878753923320621321011 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro A t hA left right s13
  exact ToneLaw.arc hA (by norm_num) (by norm_num) left right s13 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim4 : Prop :=
  ∀ A x y : ℝ, 0 ≤ A → x^2+y^2=1 →
    ToneLaw.Seen A (-23137919136155 : ℝ) (17531020223319 : ℝ) (3489292400000000 : ℝ) (1040737521908 : ℝ) x y →
    ToneLaw.Seen A (-5151063086037 : ℝ) (-1820467591804 : ℝ) (1222570510000000 : ℝ) (45001793943 : ℝ) x y →
    ToneLaw.Seen A (3387288011800 : ℝ) (1813048011085 : ℝ) (1063663460000000 : ℝ) (161821790241 : ℝ) x y →
    ToneLaw.Seen A (12578180408835 : ℝ) (-11981154364351 : ℝ) (3637131580000000 : ℝ) (676280026344 : ℝ) x y →
    A / (8990909627454849/1000000000000000 : ℝ) ≤ (6452003529993475100000000000000000000000/133773531893714980385967718560137532339 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro A x y hA hc s1 s3 s10 s13
  rw [div_le_iff₀ (show 0 < (8990909627454849/1000000000000000 : ℝ) by norm_num)]
  rw [show (6452003529993475100000000000000000000000/133773531893714980385967718560137532339 : ℝ)*(8990909627454849/1000000000000000 : ℝ) = (6452003529993475100000000/14878753923320621321011 : ℝ) by norm_num]
  rcases ToneLaw.circle hc with ⟨t,l,h,H|H|H|H⟩
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s1 s10
    exact check0 A t hA l h s1 s10
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s1
    exact check1 A t hA l h (ToneLaw.rot1 s1)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s3 s13
    exact check2 A t hA l h (ToneLaw.rot2 s3) (ToneLaw.rot2 s13)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s13
    exact check3 A t hA l h (ToneLaw.rot3 s13)

def claim5 : Prop :=
  (-373557303/1773926345 : ℝ)^2+(-1734148096/1773926345 : ℝ)^2=1

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  0 ≤ (35723912673655009679/15491071687922042500000 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (-26305481797525 : ℝ)*(-373557303/1773926345 : ℝ)+(13140409423878 : ℝ)*(-1734148096/1773926345 : ℝ) ≤ (4156232210000000 : ℝ)*(35723912673655009679/15491071687922042500000 : ℝ)+(829156452495 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (-23137919136155 : ℝ)*(-373557303/1773926345 : ℝ)+(17531020223319 : ℝ)*(-1734148096/1773926345 : ℝ) ≤ (3489292400000000 : ℝ)*(35723912673655009679/15491071687922042500000 : ℝ)+(1040737521908 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  (-13380485781387 : ℝ)*(-373557303/1773926345 : ℝ)+(-5453935548805 : ℝ)*(-1734148096/1773926345 : ℝ) ≤ (3715749670000000 : ℝ)*(35723912673655009679/15491071687922042500000 : ℝ)+(115633591977 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (-5151063086037 : ℝ)*(-373557303/1773926345 : ℝ)+(-1820467591804 : ℝ)*(-1734148096/1773926345 : ℝ) ≤ (1222570510000000 : ℝ)*(35723912673655009679/15491071687922042500000 : ℝ)+(45001793943 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  (-3784563674219 : ℝ)*(-373557303/1773926345 : ℝ)+(-1945507343655 : ℝ)*(-1734148096/1773926345 : ℝ) ≤ (1944096670000000 : ℝ)*(35723912673655009679/15491071687922042500000 : ℝ)+(34630365706 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  (-1336215929377 : ℝ)*(-373557303/1773926345 : ℝ)+(-83863598788 : ℝ)*(-1734148096/1773926345 : ℝ) ≤ (1939852680000000 : ℝ)*(35723912673655009679/15491071687922042500000 : ℝ)+(42695720063 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (-196674856189 : ℝ)*(-373557303/1773926345 : ℝ)+(-169605369212 : ℝ)*(-1734148096/1773926345 : ℝ) ≤ (858382100000000 : ℝ)*(35723912673655009679/15491071687922042500000 : ℝ)+(5060001847 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  (0 : ℝ)*(-373557303/1773926345 : ℝ)+(0 : ℝ)*(-1734148096/1773926345 : ℝ) ≤ (233570000000 : ℝ)*(35723912673655009679/15491071687922042500000 : ℝ)+(149940477 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  (196674856189 : ℝ)*(-373557303/1773926345 : ℝ)+(169605369212 : ℝ)*(-1734148096/1773926345 : ℝ) ≤ (638504860000000 : ℝ)*(35723912673655009679/15491071687922042500000 : ℝ)+(5060001847 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  (1336215929377 : ℝ)*(-373557303/1773926345 : ℝ)+(83863598788 : ℝ)*(-1734148096/1773926345 : ℝ) ≤ (1574746200000000 : ℝ)*(35723912673655009679/15491071687922042500000 : ℝ)+(42695720063 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  (3387288011800 : ℝ)*(-373557303/1773926345 : ℝ)+(1813048011085 : ℝ)*(-1734148096/1773926345 : ℝ) ≤ (1063663460000000 : ℝ)*(35723912673655009679/15491071687922042500000 : ℝ)+(161821790241 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  (5810242974409 : ℝ)*(-373557303/1773926345 : ℝ)+(-3722819856345 : ℝ)*(-1734148096/1773926345 : ℝ) ≤ (2397474380000000 : ℝ)*(35723912673655009679/15491071687922042500000 : ℝ)+(218346077152 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  (11667465577131 : ℝ)*(-373557303/1773926345 : ℝ)+(-11640850625869 : ℝ)*(-1734148096/1773926345 : ℝ) ≤ (4121683120000000 : ℝ)*(35723912673655009679/15491071687922042500000 : ℝ)+(679037879658 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  (12578180408835 : ℝ)*(-373557303/1773926345 : ℝ)+(-11981154364351 : ℝ)*(-1734148096/1773926345 : ℝ) ≤ (3637131580000000 : ℝ)*(35723912673655009679/15491071687922042500000 : ℝ)+(676280026344 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  (-26621095/107596633 : ℝ)^2+(-104251392/107596633 : ℝ)^2=1

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  0 ≤ (986972538459497252019/391343111785970140000000 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  (-26305481797525 : ℝ)*(-26621095/107596633 : ℝ)+(13140409423878 : ℝ)*(-104251392/107596633 : ℝ) ≤ (4156232210000000 : ℝ)*(986972538459497252019/391343111785970140000000 : ℝ)+(-829156452495 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  (-23137919136155 : ℝ)*(-26621095/107596633 : ℝ)+(17531020223319 : ℝ)*(-104251392/107596633 : ℝ) ≤ (3489292400000000 : ℝ)*(986972538459497252019/391343111785970140000000 : ℝ)+(-1040737521908 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  (-13380485781387 : ℝ)*(-26621095/107596633 : ℝ)+(-5453935548805 : ℝ)*(-104251392/107596633 : ℝ) ≤ (3715749670000000 : ℝ)*(986972538459497252019/391343111785970140000000 : ℝ)+(-115633591977 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  (-5151063086037 : ℝ)*(-26621095/107596633 : ℝ)+(-1820467591804 : ℝ)*(-104251392/107596633 : ℝ) ≤ (1222570510000000 : ℝ)*(986972538459497252019/391343111785970140000000 : ℝ)+(-45001793943 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

def claim27 : Prop :=
  (-3784563674219 : ℝ)*(-26621095/107596633 : ℝ)+(-1945507343655 : ℝ)*(-104251392/107596633 : ℝ) ≤ (1944096670000000 : ℝ)*(986972538459497252019/391343111785970140000000 : ℝ)+(-34630365706 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  norm_num

def claim28 : Prop :=
  (-1336215929377 : ℝ)*(-26621095/107596633 : ℝ)+(-83863598788 : ℝ)*(-104251392/107596633 : ℝ) ≤ (1939852680000000 : ℝ)*(986972538459497252019/391343111785970140000000 : ℝ)+(-42695720063 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  (-196674856189 : ℝ)*(-26621095/107596633 : ℝ)+(-169605369212 : ℝ)*(-104251392/107596633 : ℝ) ≤ (858382100000000 : ℝ)*(986972538459497252019/391343111785970140000000 : ℝ)+(-5060001847 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  norm_num

def claim30 : Prop :=
  (0 : ℝ)*(-26621095/107596633 : ℝ)+(0 : ℝ)*(-104251392/107596633 : ℝ) ≤ (233570000000 : ℝ)*(986972538459497252019/391343111785970140000000 : ℝ)+(-149940477 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  (196674856189 : ℝ)*(-26621095/107596633 : ℝ)+(169605369212 : ℝ)*(-104251392/107596633 : ℝ) ≤ (638504860000000 : ℝ)*(986972538459497252019/391343111785970140000000 : ℝ)+(-5060001847 : ℝ)

private theorem check31 : claim31 := by
  unfold claim31
  norm_num

def claim32 : Prop :=
  (1336215929377 : ℝ)*(-26621095/107596633 : ℝ)+(83863598788 : ℝ)*(-104251392/107596633 : ℝ) ≤ (1574746200000000 : ℝ)*(986972538459497252019/391343111785970140000000 : ℝ)+(-42695720063 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  norm_num

def claim33 : Prop :=
  (3387288011800 : ℝ)*(-26621095/107596633 : ℝ)+(1813048011085 : ℝ)*(-104251392/107596633 : ℝ) ≤ (1063663460000000 : ℝ)*(986972538459497252019/391343111785970140000000 : ℝ)+(-161821790241 : ℝ)

private theorem check33 : claim33 := by
  unfold claim33
  norm_num

def claim34 : Prop :=
  (5810242974409 : ℝ)*(-26621095/107596633 : ℝ)+(-3722819856345 : ℝ)*(-104251392/107596633 : ℝ) ≤ (2397474380000000 : ℝ)*(986972538459497252019/391343111785970140000000 : ℝ)+(-218346077152 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  norm_num

def claim35 : Prop :=
  (11667465577131 : ℝ)*(-26621095/107596633 : ℝ)+(-11640850625869 : ℝ)*(-104251392/107596633 : ℝ) ≤ (4121683120000000 : ℝ)*(986972538459497252019/391343111785970140000000 : ℝ)+(-679037879658 : ℝ)

private theorem check35 : claim35 := by
  unfold claim35
  norm_num

def claim36 : Prop :=
  (12578180408835 : ℝ)*(-26621095/107596633 : ℝ)+(-11981154364351 : ℝ)*(-104251392/107596633 : ℝ) ≤ (3637131580000000 : ℝ)*(986972538459497252019/391343111785970140000000 : ℝ)+(-676280026344 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  norm_num

theorem constraints : (((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ (claim7 ∧ claim8)))) ∧ (((claim9 ∧ claim10) ∧ (claim11 ∧ claim12)) ∧ ((claim13 ∧ claim14) ∧ (claim15 ∧ (claim16 ∧ claim17))))) ∧ ((((claim18 ∧ claim19) ∧ (claim20 ∧ claim21)) ∧ ((claim22 ∧ claim23) ∧ (claim24 ∧ (claim25 ∧ claim26)))) ∧ (((claim27 ∧ claim28) ∧ (claim29 ∧ (claim30 ∧ claim31))) ∧ ((claim32 ∧ claim33) ∧ (claim34 ∧ (claim35 ∧ claim36)))))) :=
  ⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, ⟨check7, check8⟩⟩⟩⟩, ⟨⟨⟨check9, check10⟩, ⟨check11, check12⟩⟩, ⟨⟨check13, check14⟩, ⟨check15, ⟨check16, check17⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check18, check19⟩, ⟨check20, check21⟩⟩, ⟨⟨check22, check23⟩, ⟨check24, ⟨check25, check26⟩⟩⟩⟩, ⟨⟨⟨check27, check28⟩, ⟨check29, ⟨check30, check31⟩⟩⟩, ⟨⟨check32, check33⟩, ⟨check34, ⟨check35, check36⟩⟩⟩⟩⟩⟩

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
