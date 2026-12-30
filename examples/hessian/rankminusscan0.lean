-- With a fixed mixed entry the gap theorem uses the full exponential.
-- Fourier profiles, identification of flat jets, shells and analytic tails are external.
import PhysicsCAS.Hessian

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

def claim0 : Prop :=
  HessianLaw.Gap (5:ℚ) (248000/3:ℚ)

private theorem check0 : claim0 := by
  unfold claim0
  apply HessianLaw.gap
  apply HessianLaw.bound (k:=(775/192:ℚ))
  · apply Polygon.uniform
    decide +kernel
  · decide +kernel

def claim1 : Prop :=
  5≤(5:ℚ) ∧ (5:ℚ)≤(7:ℚ) ∧ (7:ℚ)≤7 ∧
  0<(1/10000:ℚ) ∧ (1/10000:ℚ)≤(1/10000:ℚ) ∧
  0<(775/192:ℚ) ∧ 0<(451825344315393103810797222173760688124895739349750643967666278931784105938138094418795952367282542303130064210160510128621/311041214141299036518346073828586994955136725720321512496778523874282836914062500000000000000000000000000000000000000000000000000000000000:ℚ) ∧
  0<(10315087889742575394288880767997/85899345920000000000000000000000000000000:ℚ) ∧ (10315087889742575394288880767997/85899345920000000000000000000000000000000:ℚ)≤20*4^5*(775/192:ℚ)*(451825344315393103810797222173760688124895739349750643967666278931784105938138094418795952367282542303130064210160510128621/311041214141299036518346073828586994955136725720321512496778523874282836914062500000000000000000000000000000000000000000000000000000000000:ℚ) ∧
  20*4^5*(2435302784238179961069534551469/156250000000000000000000000000:ℚ)*(7229205509046289661064800658091521288634823264066027654364004841706307539864430539880431662015685914791168387180159997600061/4976659426260784584293537181257391919282187611525144199948456381988525390625000000000000000000000000000000000000000000000000000000000000000:ℚ)*(5000500025000833354167083340277876985367077271/5000000000000000000000000000000000000000000000:ℚ)≤(199167665074440623391675247956343/429496729600000000000000000000000000000000:ℚ)

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  2*16*(7:ℚ)*(1/10000:ℚ)≤225 ∧
  2*15^2*(7:ℚ)^14*(1/10000:ℚ)^10=(13841287201/593049600000000000000000000000000000000000000000:ℚ)*1307674368000 ∧
  (15885435205256604446172234947261471361070426691/1019215872000000000000000000000000000000000000:ℚ)+(13841287201/593049600000000000000000000000000000000000000000:ℚ)≤(2435302784238179961069534551469/156250000000000000000000000000:ℚ) ∧
  (5/768:ℚ)*((7:ℚ)^4+(-1:ℚ)*(7:ℚ))*(1/10000:ℚ)^0+(0:ℚ)*((7:ℚ)^5+(1:ℚ)*(7:ℚ))*(1/10000:ℚ)^1+(5/18432:ℚ)*((7:ℚ)^6+(-1:ℚ)*(7:ℚ))*(1/10000:ℚ)^2+(0:ℚ)*((7:ℚ)^7+(1:ℚ)*(7:ℚ))*(1/10000:ℚ)^3+(5/1032192:ℚ)*((7:ℚ)^8+(-1:ℚ)*(7:ℚ))*(1/10000:ℚ)^4+(1/37158912:ℚ)*((7:ℚ)^9+(1:ℚ)*(7:ℚ))*(1/10000:ℚ)^5+(5/99090432:ℚ)*((7:ℚ)^10+(-1:ℚ)*(7:ℚ))*(1/10000:ℚ)^6+(1/1634992128:ℚ)*((7:ℚ)^11+(1:ℚ)*(7:ℚ))*(1/10000:ℚ)^7+(5/14269022208:ℚ)*((7:ℚ)^12+(-1:ℚ)*(7:ℚ))*(1/10000:ℚ)^8+(1/156959244288:ℚ)*((7:ℚ)^13+(1:ℚ)*(7:ℚ))*(1/10000:ℚ)^9=(15885435205256604446172234947261471361070426691/1019215872000000000000000000000000000000000000:ℚ)

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  0<(1/200:ℚ) ∧ 0≤(8000000:ℚ) ∧ 0<(7600:ℚ) ∧
  (10315087889742575394288880767997/53687091200000000000000000000000:ℚ)=(10315087889742575394288880767997/85899345920000000000000000000000000000000:ℚ)*(8000000:ℚ)^4*(1/200:ℚ)^8 ∧
  (98696044010893586188807139859649302879409/144400000000000000000000000000000000000000000000:ℚ)*(7600:ℚ)^2=(314159265358979323847/50000000000000000000:ℚ)^2 ∧
  0<(17371701761056636004966467207086369465259/50000000000000000000000000000000000:ℚ) ∧ (98696044010893586188807139859649302879409/144400000000000000000000000000000000000000000000:ℚ)≤(10315087889742575394288880767997/85899345920000000000000000000000000000000:ℚ)*(1/200:ℚ)^8*(17371701761056636004966467207086369465259/50000000000000000000000000000000000:ℚ)^4 ∧
  (10315087889742575394288880767997/53687091200000000000000000000000:ℚ) > (98696044010893586188807139859649302879409/144400000000000000000000000000000000000000000000:ℚ)

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  0<(10315087889742575394288880767997/53687091200000000000000000000000:ℚ) ∧ 0<(716718052428358293151639537992647/50000000000000000000000000000000:ℚ) ∧
  (314159265358979323847/50000000000000000000:ℚ)^2≤(10315087889742575394288880767997/53687091200000000000000000000000:ℚ)*(716718052428358293151639537992647/50000000000000000000000000000000:ℚ)^2

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  (4/125:ℚ)*(1/25:ℚ) = -(-4/3125:ℚ) ∧ (1/25:ℚ)≠0 ∧
  0<(4/125:ℚ) ∧
  (1-5*(1/200:ℚ)^2/4)*(4/125:ℚ) > (3*(1/200:ℚ)/4)^2

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  (1/250:ℚ)*(-1/10000000:ℚ) = -(1/2500000000:ℚ) ∧ (-1/10000000:ℚ)≠0 ∧
  0<(1/250:ℚ) ∧
  (1-5*(1/200:ℚ)^2/4)*(1/250:ℚ) > (3*(1/200:ℚ)/4)^2

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  0<(1/5:ℚ) ∧ (5/2:ℚ)≠0

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  0<(1/5:ℚ) ∧ (-5/2:ℚ)≠0

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

def claim9 : Prop :=
  (1089/1277000:ℚ)*(-154517/671088640000000:ℚ) = -(131769/671088640000000000:ℚ) ∧ (-154517/671088640000000:ℚ)≠0 ∧
  0<(1089/1277000:ℚ) ∧
  (1-5*(1/200:ℚ)^2/4)*(1089/1277000:ℚ) > (3*(1/200:ℚ)/4)^2

private theorem check9 : claim9 := by
  unfold claim9
  decide +kernel

def claim10 : Prop :=
  0<(1/5:ℚ) ∧ (-5/64:ℚ)≠0

private theorem check10 : claim10 := by
  unfold claim10
  decide +kernel

def claim11 : Prop :=
  0<(1/5:ℚ) ∧ (5/64:ℚ)≠0

private theorem check11 : claim11 := by
  unfold claim11
  decide +kernel

def claim12 : Prop :=
  (3721/559400:ℚ)*(-10407637/3355443200000000:ℚ) = -(13845841/671088640000000000:ℚ) ∧ (-10407637/3355443200000000:ℚ)≠0 ∧
  0<(3721/559400:ℚ) ∧
  (1-5*(1/200:ℚ)^2/4)*(3721/559400:ℚ) > (3*(1/200:ℚ)/4)^2

private theorem check12 : claim12 := by
  unfold claim12
  decide +kernel

def claim13 : Prop :=
  (9/5050:ℚ)*(101/512000:ℚ) = -(-9/25600000:ℚ) ∧ (101/512000:ℚ)≠0 ∧
  0<(9/5050:ℚ) ∧
  (1-5*(1/200:ℚ)^2/4)*(9/5050:ℚ) > (3*(1/200:ℚ)/4)^2

private theorem check13 : claim13 := by
  unfold claim13
  decide +kernel

def claim14 : Prop :=
  0<(2/5:ℚ) ∧ (45/8:ℚ)≠0

private theorem check14 : claim14 := by
  unfold claim14
  decide +kernel

def claim15 : Prop :=
  (121/3050:ℚ)*(7381/512000:ℚ) = -(-14641/25600000:ℚ) ∧ (7381/512000:ℚ)≠0 ∧
  0<(121/3050:ℚ) ∧
  (1-5*(1/200:ℚ)^2/4)*(121/3050:ℚ) > (3*(1/200:ℚ)/4)^2

private theorem check15 : claim15 := by
  unfold claim15
  decide +kernel

def claim16 : Prop :=
  0<(2/5:ℚ) ∧ (-45/8:ℚ)≠0

private theorem check16 : claim16 := by
  unfold claim16
  decide +kernel

def claim17 : Prop :=
  0<(1/5:ℚ) ∧ (45/8:ℚ)≠0

private theorem check17 : claim17 := by
  unfold claim17
  decide +kernel

def claim18 : Prop :=
  0<(1/5:ℚ) ∧ (-45/8:ℚ)≠0

private theorem check18 : claim18 := by
  unfold claim18
  decide +kernel

def claim19 : Prop :=
  (1/43850:ℚ)*(-877/838860800000000:ℚ) = -(1/41943040000000000:ℚ) ∧ (-877/838860800000000:ℚ)≠0 ∧
  0<(1/43850:ℚ) ∧
  (1-5*(1/200:ℚ)^2/4)*(1/43850:ℚ) > (3*(1/200:ℚ)/4)^2

private theorem check19 : claim19 := by
  unfold claim19
  decide +kernel

def claim20 : Prop :=
  (9/20200:ℚ)*(-909/3355443200000000:ℚ) = -(81/671088640000000000:ℚ) ∧ (-909/3355443200000000:ℚ)≠0 ∧
  0<(9/20200:ℚ) ∧
  (1-5*(1/200:ℚ)^2/4)*(9/20200:ℚ) > (3*(1/200:ℚ)/4)^2

private theorem check20 : claim20 := by
  unfold claim20
  decide +kernel

def claim21 : Prop :=
  0<(1:ℚ) ∧ (3/8:ℚ)≠0

private theorem check21 : claim21 := by
  unfold claim21
  decide +kernel

def claim22 : Prop :=
  (121/12200:ℚ)*(-108065221/3355443200000000:ℚ) = -(214358881/671088640000000000:ℚ) ∧ (-108065221/3355443200000000:ℚ)≠0 ∧
  0<(121/12200:ℚ) ∧
  (1-5*(1/200:ℚ)^2/4)*(121/12200:ℚ) > (3*(1/200:ℚ)/4)^2

private theorem check22 : claim22 := by
  unfold claim22
  decide +kernel

def claim23 : Prop :=
  0<(1:ℚ) ∧ (-3/8:ℚ)≠0

private theorem check23 : claim23 := by
  unfold claim23
  decide +kernel

def claim24 : Prop :=
  (1/1600:ℚ)*(-1/1677721600:ℚ) = -(1/2684354560000:ℚ) ∧ (-1/1677721600:ℚ)≠0 ∧
  0<(1/1600:ℚ) ∧
  (1-5*(1/200:ℚ)^2/4)*(1/1600:ℚ) > (3*(1/200:ℚ)/4)^2

private theorem check24 : claim24 := by
  unfold claim24
  decide +kernel

def claim25 : Prop :=
  0<(1:ℚ) ∧ (-11/8:ℚ)≠0

private theorem check25 : claim25 := by
  unfold claim25
  decide +kernel

def claim26 : Prop :=
  (1/64:ℚ)*(-625/67108864:ℚ) = -(625/4294967296:ℚ) ∧ (-625/67108864:ℚ)≠0 ∧
  0<(1/64:ℚ) ∧
  (1-5*(1/200:ℚ)^2/4)*(1/64:ℚ) > (3*(1/200:ℚ)/4)^2

private theorem check26 : claim26 := by
  unfold claim26
  decide +kernel

def claim27 : Prop :=
  0<(1:ℚ) ∧ (11/8:ℚ)≠0

private theorem check27 : claim27 := by
  unfold claim27
  decide +kernel

def claim28 : Prop :=
  (2/625:ℚ)*(-1/2048000000:ℚ) = -(1/640000000000:ℚ) ∧ (-1/2048000000:ℚ)≠0 ∧
  0<(2/625:ℚ) ∧
  (1-5*(1/200:ℚ)^2/4)*(2/625:ℚ) > (3*(1/200:ℚ)/4)^2

private theorem check28 : claim28 := by
  unfold claim28
  decide +kernel

def claim29 : Prop :=
  0<(2/5:ℚ) ∧ 0<(2/5:ℚ) ∧
  ¬((5/32:ℚ)*(-5/4:ℚ)≤0 ∧ (5/32:ℚ)^2*(2/5:ℚ)=(-5/4:ℚ)^2*(2/5:ℚ))

private theorem check29 : claim29 := by
  unfold claim29
  decide +kernel

def claim30 : Prop :=
  ¬((5/32:ℚ)*(5/4:ℚ)≤0 ∧ (5/32:ℚ)^2*(2/5:ℚ)=(5/4:ℚ)^2*(2/5:ℚ))

private theorem check30 : claim30 := by
  unfold claim30
  decide +kernel

def claim31 : Prop :=
  ¬((-5/32:ℚ)*(-5/4:ℚ)≤0 ∧ (-5/32:ℚ)^2*(2/5:ℚ)=(-5/4:ℚ)^2*(2/5:ℚ))

private theorem check31 : claim31 := by
  unfold claim31
  decide +kernel

def claim32 : Prop :=
  ¬((-5/32:ℚ)*(5/4:ℚ)≤0 ∧ (-5/32:ℚ)^2*(2/5:ℚ)=(5/4:ℚ)^2*(2/5:ℚ))

private theorem check32 : claim32 := by
  unfold claim32
  decide +kernel

def claim33 : Prop :=
  (1/125:ℚ)*(1/6400:ℚ) = -(-1/800000:ℚ) ∧ (1/6400:ℚ)≠0 ∧
  0<(1/125:ℚ) ∧
  (1-5*(1/200:ℚ)^2/4)*(1/125:ℚ) > (3*(1/200:ℚ)/4)^2

private theorem check33 : claim33 := by
  unfold claim33
  decide +kernel

def claim34 : Prop :=
  (1/1000:ℚ)*(-1/2621440000000:ℚ) = -(1/2621440000000000:ℚ) ∧ (-1/2621440000000:ℚ)≠0 ∧
  0<(1/1000:ℚ) ∧
  (1-5*(1/200:ℚ)^2/4)*(1/1000:ℚ) > (3*(1/200:ℚ)/4)^2

private theorem check34 : claim34 := by
  unfold claim34
  decide +kernel

def claim35 : Prop :=
  0<(1/5:ℚ) ∧ (-5/16:ℚ)≠0

private theorem check35 : claim35 := by
  unfold claim35
  decide +kernel

def claim36 : Prop :=
  0<(1/5:ℚ) ∧ (5/16:ℚ)≠0

private theorem check36 : claim36 := by
  unfold claim36
  decide +kernel

def claim37 : Prop :=
  (1/500:ℚ)*(-1/1310720000000:ℚ) = -(1/655360000000000:ℚ) ∧ (-1/1310720000000:ℚ)≠0 ∧
  0<(1/500:ℚ) ∧
  (1-5*(1/200:ℚ)^2/4)*(1/500:ℚ) > (3*(1/200:ℚ)/4)^2

private theorem check37 : claim37 := by
  unfold claim37
  decide +kernel

def claim38 : Prop :=
  ¬((5/32:ℚ)*(5/32:ℚ)≤0 ∧ (5/32:ℚ)^2*(2/5:ℚ)=(5/32:ℚ)^2*(2/5:ℚ))

private theorem check38 : claim38 := by
  unfold claim38
  decide +kernel

def claim39 : Prop :=
  ¬((-5/32:ℚ)*(-5/32:ℚ)≤0 ∧ (-5/32:ℚ)^2*(2/5:ℚ)=(-5/32:ℚ)^2*(2/5:ℚ))

private theorem check39 : claim39 := by
  unfold claim39
  decide +kernel

def claim40 : Prop :=
  (1/508:ℚ)*(127/3276800000:ℚ) = -(-1/13107200000:ℚ) ∧ (127/3276800000:ℚ)≠0 ∧
  0<(1/508:ℚ) ∧
  (1-5*(1/200:ℚ)^2/4)*(1/508:ℚ) > (3*(1/200:ℚ)/4)^2

private theorem check40 : claim40 := by
  unfold claim40
  decide +kernel

def claim41 : Prop :=
  (1/532:ℚ)*(133/838860800000:ℚ) = -(-1/3355443200000:ℚ) ∧ (133/838860800000:ℚ)≠0 ∧
  0<(1/532:ℚ) ∧
  (1-5*(1/200:ℚ)^2/4)*(1/532:ℚ) > (3*(1/200:ℚ)/4)^2

private theorem check41 : claim41 := by
  unfold claim41
  decide +kernel

def claim42 : Prop :=
  (1/608:ℚ)*(-19/707788800000:ℚ) = -(1/22649241600000:ℚ) ∧ (-19/707788800000:ℚ)≠0 ∧
  0<(1/608:ℚ) ∧
  (1-5*(1/200:ℚ)^2/4)*(1/608:ℚ) > (3*(1/200:ℚ)/4)^2

private theorem check42 : claim42 := by
  unfold claim42
  decide +kernel

def claim43 : Prop :=
  (1/532:ℚ)*(133/52428800000:ℚ) = -(-1/209715200000:ℚ) ∧ (133/52428800000:ℚ)≠0

private theorem check43 : claim43 := by
  unfold claim43
  decide +kernel

def claim44 : Prop :=
  (1/628:ℚ)*(157/214748364800000:ℚ) = -(-1/858993459200000:ℚ) ∧ (157/214748364800000:ℚ)≠0 ∧
  0<(1/628:ℚ) ∧
  (1-5*(1/200:ℚ)^2/4)*(1/628:ℚ) > (3*(1/200:ℚ)/4)^2

private theorem check44 : claim44 := by
  unfold claim44
  decide +kernel

def claim45 : Prop :=
  (1/1000:ℚ)*(-1/671088640000000:ℚ) = -(1/671088640000000000:ℚ) ∧ (-1/671088640000000:ℚ)≠0

private theorem check45 : claim45 := by
  unfold claim45
  decide +kernel

def claim46 : Prop :=
  (4/1945:ℚ)*(389/80000000000000:ℚ) = -(-1/100000000000000:ℚ) ∧ (389/80000000000000:ℚ)≠0 ∧
  0<(4/1945:ℚ) ∧
  (1-5*(1/200:ℚ)^2/4)*(4/1945:ℚ) > (3*(1/200:ℚ)/4)^2

private theorem check46 : claim46 := by
  unfold claim46
  decide +kernel

def claim47 : Prop :=
  0<(1/25:ℚ) ∧ (-15/2:ℚ)≠0

private theorem check47 : claim47 := by
  unfold claim47
  decide +kernel

def claim48 : Prop :=
  0<(1/25:ℚ) ∧ (15/2:ℚ)≠0

private theorem check48 : claim48 := by
  unfold claim48
  decide +kernel

def claim49 : Prop :=
  (1/3250:ℚ)*(-13/25000000000000000:ℚ) = -(1/6250000000000000000:ℚ) ∧ (-13/25000000000000000:ℚ)≠0 ∧
  0<(1/3250:ℚ) ∧
  (1-5*(1/200:ℚ)^2/4)*(1/3250:ℚ) > (3*(1/200:ℚ)/4)^2

private theorem check49 : claim49 := by
  unfold claim49
  decide +kernel

theorem constraints : (((((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ (claim9 ∧ (claim10 ∧ claim11)))) ∧ (((claim12 ∧ (claim13 ∧ claim14)) ∧ (claim15 ∧ (claim16 ∧ claim17))) ∧ ((claim18 ∧ (claim19 ∧ claim20)) ∧ ((claim21 ∧ claim22) ∧ (claim23 ∧ claim24))))) ∧ ((((claim25 ∧ (claim26 ∧ claim27)) ∧ (claim28 ∧ (claim29 ∧ claim30))) ∧ ((claim31 ∧ (claim32 ∧ claim33)) ∧ (claim34 ∧ (claim35 ∧ claim36)))) ∧ (((claim37 ∧ (claim38 ∧ claim39)) ∧ (claim40 ∧ (claim41 ∧ claim42))) ∧ ((claim43 ∧ (claim44 ∧ claim45)) ∧ ((claim46 ∧ claim47) ∧ (claim48 ∧ claim49)))))) :=
  ⟨⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨check9, ⟨check10, check11⟩⟩⟩⟩, ⟨⟨⟨check12, ⟨check13, check14⟩⟩, ⟨check15, ⟨check16, check17⟩⟩⟩, ⟨⟨check18, ⟨check19, check20⟩⟩, ⟨⟨check21, check22⟩, ⟨check23, check24⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check25, ⟨check26, check27⟩⟩, ⟨check28, ⟨check29, check30⟩⟩⟩, ⟨⟨check31, ⟨check32, check33⟩⟩, ⟨check34, ⟨check35, check36⟩⟩⟩⟩, ⟨⟨⟨check37, ⟨check38, check39⟩⟩, ⟨check40, ⟨check41, check42⟩⟩⟩, ⟨⟨check43, ⟨check44, check45⟩⟩, ⟨⟨check46, check47⟩, ⟨check48, check49⟩⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms RadiativeLaw.symmetric
#print axioms Polygon.uniform
#print axioms HessianLaw.combined
#print axioms HessianLaw.radicals
#print axioms HessianLaw.separate
#print axioms HessianLaw.isolated
#print axioms HessianLaw.diagonal
#print axioms HessianLaw.synthesis
#print axioms HessianLaw.scale_mixed
#print axioms HessianLaw.bound
#print axioms HessianLaw.discriminant
#print axioms HessianLaw.split
#print axioms HessianLaw.gap
#print axioms HessianLaw.angle_bound
#print axioms HessianLaw.displacement
