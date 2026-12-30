-- Analytic expansion, lattice tail, input enumeration and interval construction are external.
-- Check the integer reduction, projected power sums and interval endpoint comparisons.
import PhysicsCAS.Deform

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

def claim0 : Prop :=
  33649 = 33649 ∧ 967≤967 ∧ 967≤33649 ∧
  (0:ℚ)≤(0:ℚ)

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  (-4/45:ℚ)<(0:ℚ)

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  (0:ℚ)<(4/45:ℚ)

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  967 = 967 ∧ 458≤458 ∧ 458≤967 ∧
  (10:ℚ)≤(20:ℚ)

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  (498245020281760464970492316941523/50000000000000000000000000000000:ℚ)<(10:ℚ)

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  (20:ℚ)<(200447630073912521964771768105181/10000000000000000000000000000000:ℚ)

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  458 = 458 ∧ 358≤364 ∧ 364≤458 ∧
  (-10:ℚ)≤(10:ℚ)

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  (-64016369883156877847584866261653/6250000000000000000000000000000:ℚ)<(-10:ℚ)

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  (10:ℚ)<(64016369883156877847584866261653/6250000000000000000000000000000:ℚ)

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

def claim9 : Prop :=
  364 = 364 ∧ 24≤30 ∧ 30≤364 ∧
  (90:ℚ)≤(100:ℚ)

private theorem check9 : claim9 := by
  unfold claim9
  decide +kernel

def claim10 : Prop :=
  (8984054836971821902688763625224719/100000000000000000000000000000000:ℚ)<(90:ℚ)

private theorem check10 : claim10 := by
  unfold claim10
  decide +kernel

def claim11 : Prop :=
  (100:ℚ)<(5069634003868538714039338781230097/50000000000000000000000000000000:ℚ)

private theorem check11 : claim11 := by
  unfold claim11
  decide +kernel

def claim12 : Prop :=
  30 = 30 ∧ 4≤5 ∧ 5≤30

private theorem check12 : claim12 := by
  unfold claim12
  decide +kernel

def claim13 : Prop :=
  (474580777287752840182529226984399/100000000000000000000000000000000:ℚ)<(10:ℚ)

private theorem check13 : claim13 := by
  unfold claim13
  decide +kernel

def claim14 : Prop :=
  (20:ℚ)<(2226469152305972087125535415551139/100000000000000000000000000000000:ℚ)

private theorem check14 : claim14 := by
  unfold claim14
  decide +kernel

def claim15 : Prop :=
  3≤5 ∧ 5=5

private theorem check15 : claim15 := by
  unfold claim15
  decide +kernel

def claim16 : Prop :=
  ((-1:ℚ)^1+(-5/9:ℚ)^1+(-1/9:ℚ)^1+(7/9:ℚ)^1+(8/9:ℚ)^1)=(0:ℚ)

private theorem check16 : claim16 := by
  unfold claim16
  decide +kernel

def claim17 : Prop :=
  (0:ℚ)≤(0:ℚ) ∧ (0:ℚ)≤(0:ℚ)

private theorem check17 : claim17 := by
  unfold claim17
  decide +kernel

def claim18 : Prop :=
  ((-1:ℚ)^2+(-5/9:ℚ)^2+(-1/9:ℚ)^2+(7/9:ℚ)^2+(8/9:ℚ)^2)=(220/81:ℚ) ∧
  (1792458728879709975618383786906339/100000000000000000000000000000000:ℚ)≤(1795715202481804156623463870054807/100000000000000000000000000000000:ℚ)

private theorem check18 : claim18 := by
  unfold claim18
  decide +kernel

def claim19 : Prop :=
  (10:ℚ)≤(1792458728879709975618383786906339/100000000000000000000000000000000:ℚ) ∧ (1795715202481804156623463870054807/100000000000000000000000000000000:ℚ)≤(20:ℚ)

private theorem check19 : claim19 := by
  unfold claim19
  decide +kernel

def claim20 : Prop :=
  ((-1:ℚ)^3+(-5/9:ℚ)^3+(-1/9:ℚ)^3+(7/9:ℚ)^3+(8/9:ℚ)^3)=(0:ℚ) ∧
  (-22277928023283735797333346901777/400000000000000000000000000000000:ℚ)≤(22277928023283735797333346901777/400000000000000000000000000000000:ℚ)

private theorem check20 : claim20 := by
  unfold claim20
  decide +kernel

def claim21 : Prop :=
  (-10:ℚ)≤(-22277928023283735797333346901777/400000000000000000000000000000000:ℚ) ∧ (22277928023283735797333346901777/400000000000000000000000000000000:ℚ)≤(10:ℚ)

private theorem check21 : claim21 := by
  unfold claim21
  decide +kernel

def claim22 : Prop :=
  ((-1:ℚ)^4+(-5/9:ℚ)^4+(-1/9:ℚ)^4+(7/9:ℚ)^4+(8/9:ℚ)^4)=(13684/6561:ℚ) ∧
  (2334272734302665036885381462002187/25000000000000000000000000000000:ℚ)≤(585424870620023131654035004128371/6250000000000000000000000000000:ℚ)

private theorem check22 : claim22 := by
  unfold claim22
  decide +kernel

def claim23 : Prop :=
  (90:ℚ)≤(2334272734302665036885381462002187/25000000000000000000000000000000:ℚ) ∧ (585424870620023131654035004128371/6250000000000000000000000000000:ℚ)≤(100:ℚ)

private theorem check23 : claim23 := by
  unfold claim23
  decide +kernel

def claim24 : Prop :=
  ((-1:ℚ)^5+(-5/9:ℚ)^5+(-1/9:ℚ)^5+(7/9:ℚ)^5+(8/9:ℚ)^5)=(-1400/6561:ℚ) ∧
  (38585991935545390278304232185493/2500000000000000000000000000000:ℚ)≤(1602787583198165356874029851950733/100000000000000000000000000000000:ℚ)

private theorem check24 : claim24 := by
  unfold claim24
  decide +kernel

def claim25 : Prop :=
  (10:ℚ)≤(38585991935545390278304232185493/2500000000000000000000000000000:ℚ) ∧ (1602787583198165356874029851950733/100000000000000000000000000000000:ℚ)≤(20:ℚ)

private theorem check25 : claim25 := by
  unfold claim25
  decide +kernel

def claim26 : Prop :=
  ((-1:ℚ)^1+(-2/3:ℚ)^1+(2/9:ℚ)^1+(4/9:ℚ)^1+(1:ℚ)^1)=(0:ℚ)

private theorem check26 : claim26 := by
  unfold claim26
  decide +kernel

def claim27 : Prop :=
  ((-1:ℚ)^2+(-2/3:ℚ)^2+(2/9:ℚ)^2+(4/9:ℚ)^2+(1:ℚ)^2)=(218/81:ℚ) ∧
  (888074842445262093808063666755267/50000000000000000000000000000000:ℚ)≤(1779404484891635111180964293806403/100000000000000000000000000000000:ℚ)

private theorem check27 : claim27 := by
  unfold claim27
  decide +kernel

def claim28 : Prop :=
  (888074842445262093808063666755267/50000000000000000000000000000000:ℚ)≤(20:ℚ) ∧ (10:ℚ)≤(1779404484891635111180964293806403/100000000000000000000000000000000:ℚ)

private theorem check28 : claim28 := by
  unfold claim28
  decide +kernel

def claim29 : Prop :=
  ((-1:ℚ)^3+(-2/3:ℚ)^3+(2/9:ℚ)^3+(4/9:ℚ)^3+(1:ℚ)^3)=(-16/81:ℚ) ∧
  (89475198424886082279463567563821/25000000000000000000000000000000:ℚ)≤(184538242382009525792367204473821/50000000000000000000000000000000:ℚ)

private theorem check29 : claim29 := by
  unfold claim29
  decide +kernel

def claim30 : Prop :=
  (89475198424886082279463567563821/25000000000000000000000000000000:ℚ)≤(10:ℚ) ∧ (-10:ℚ)≤(184538242382009525792367204473821/50000000000000000000000000000000:ℚ)

private theorem check30 : claim30 := by
  unfold claim30
  decide +kernel

def claim31 : Prop :=
  ((-1:ℚ)^4+(-2/3:ℚ)^4+(2/9:ℚ)^4+(4/9:ℚ)^4+(1:ℚ)^4)=(14690/6561:ℚ) ∧
  (4973795664398232751188108075103371/50000000000000000000000000000000:ℚ)≤(4988680484908455591213786119898721/50000000000000000000000000000000:ℚ)

private theorem check31 : claim31 := by
  unfold claim31
  decide +kernel

def claim32 : Prop :=
  (4973795664398232751188108075103371/50000000000000000000000000000000:ℚ)≤(100:ℚ) ∧ (90:ℚ)≤(4988680484908455591213786119898721/50000000000000000000000000000000:ℚ)

private theorem check32 : claim32 := by
  unfold claim32
  decide +kernel

def claim33 : Prop :=
  ((-1:ℚ)^5+(-2/3:ℚ)^5+(2/9:ℚ)^5+(4/9:ℚ)^5+(1:ℚ)^5)=(-2240/19683:ℚ) ∧
  (482405453088511691914013887035903/50000000000000000000000000000000:ℚ)≤(1024099434243610469546522897955937/100000000000000000000000000000000:ℚ)

private theorem check33 : claim33 := by
  unfold claim33
  decide +kernel

def claim34 : Prop :=
  (482405453088511691914013887035903/50000000000000000000000000000000:ℚ)≤(20:ℚ) ∧ (10:ℚ)≤(1024099434243610469546522897955937/100000000000000000000000000000000:ℚ)

private theorem check34 : claim34 := by
  unfold claim34
  decide +kernel

def claim35 : Prop :=
  ((-1:ℚ)^1+(-2/3:ℚ)^1+(1/3:ℚ)^1+(1/3:ℚ)^1+(1:ℚ)^1)=(0:ℚ)

private theorem check35 : claim35 := by
  unfold claim35
  decide +kernel

def claim36 : Prop :=
  ((-1:ℚ)^2+(-2/3:ℚ)^2+(1/3:ℚ)^2+(1/3:ℚ)^2+(1:ℚ)^2)=(8/3:ℚ) ∧
  (219980080112667299951733860014341/12500000000000000000000000000000:ℚ)≤(881546883650733032869232358779/50000000000000000000000000000:ℚ)

private theorem check36 : claim36 := by
  unfold claim36
  decide +kernel

def claim37 : Prop :=
  (10:ℚ)≤(219980080112667299951733860014341/12500000000000000000000000000000:ℚ) ∧ (881546883650733032869232358779/50000000000000000000000000000:ℚ)≤(20:ℚ)

private theorem check37 : claim37 := by
  unfold claim37
  decide +kernel

def claim38 : Prop :=
  ((-1:ℚ)^3+(-2/3:ℚ)^3+(1/3:ℚ)^3+(1/3:ℚ)^3+(1:ℚ)^3)=(-2/9:ℚ) ∧
  (80666901345785671047800448459209/20000000000000000000000000000000:ℚ)≤(51814357513599227036144942871927/12500000000000000000000000000000:ℚ)

private theorem check38 : claim38 := by
  unfold claim38
  decide +kernel

def claim39 : Prop :=
  (-10:ℚ)≤(80666901345785671047800448459209/20000000000000000000000000000000:ℚ) ∧ (51814357513599227036144942871927/12500000000000000000000000000000:ℚ)≤(10:ℚ)

private theorem check39 : claim39 := by
  unfold claim39
  decide +kernel

def claim40 : Prop :=
  ((-1:ℚ)^4+(-2/3:ℚ)^4+(1/3:ℚ)^4+(1/3:ℚ)^4+(1:ℚ)^4)=(20/9:ℚ) ∧
  (9864103555275553542388791782504891/100000000000000000000000000000000:ℚ)≤(9893864628950178877493260512439683/100000000000000000000000000000000:ℚ)

private theorem check40 : claim40 := by
  unfold claim40
  decide +kernel

def claim41 : Prop :=
  (90:ℚ)≤(9864103555275553542388791782504891/100000000000000000000000000000000:ℚ) ∧ (9893864628950178877493260512439683/100000000000000000000000000000000:ℚ)≤(100:ℚ)

private theorem check41 : claim41 := by
  unfold claim41
  decide +kernel

def claim42 : Prop :=
  ((-1:ℚ)^5+(-2/3:ℚ)^5+(1/3:ℚ)^5+(1/3:ℚ)^5+(1:ℚ)^5)=(-10/81:ℚ) ∧
  (263449744436579382412880842794449/25000000000000000000000000000000:ℚ)≤(222619327517628776364474916738977/20000000000000000000000000000000:ℚ)

private theorem check42 : claim42 := by
  unfold claim42
  decide +kernel

def claim43 : Prop :=
  (10:ℚ)≤(263449744436579382412880842794449/25000000000000000000000000000000:ℚ) ∧ (222619327517628776364474916738977/20000000000000000000000000000000:ℚ)≤(20:ℚ)

private theorem check43 : claim43 := by
  unfold claim43
  decide +kernel

def claim44 : Prop :=
  ((-1:ℚ)^1+(-1/3:ℚ)^1+(-1/3:ℚ)^1+(7/9:ℚ)^1+(8/9:ℚ)^1)=(0:ℚ)

private theorem check44 : claim44 := by
  unfold claim44
  decide +kernel

def claim45 : Prop :=
  ((-1:ℚ)^2+(-1/3:ℚ)^2+(-1/3:ℚ)^2+(7/9:ℚ)^2+(8/9:ℚ)^2)=(212/81:ℚ) ∧
  (863611276461483411804678986661559/50000000000000000000000000000000:ℚ)≤(865236166060563987426732782530597/50000000000000000000000000000000:ℚ)

private theorem check45 : claim45 := by
  unfold claim45
  decide +kernel

def claim46 : Prop :=
  (863611276461483411804678986661559/50000000000000000000000000000000:ℚ)≤(20:ℚ) ∧ (10:ℚ)≤(865236166060563987426732782530597/50000000000000000000000000000000:ℚ)

private theorem check46 : claim46 := by
  unfold claim46
  decide +kernel

def claim47 : Prop :=
  ((-1:ℚ)^3+(-1/3:ℚ)^3+(-1/3:ℚ)^3+(7/9:ℚ)^3+(8/9:ℚ)^3)=(8/81:ℚ) ∧
  (-187322983384919992767033872836543/100000000000000000000000000000000:ℚ)≤(-176165941582008224633262382092239/100000000000000000000000000000000:ℚ)

private theorem check47 : claim47 := by
  unfold claim47
  decide +kernel

def claim48 : Prop :=
  (-187322983384919992767033872836543/100000000000000000000000000000000:ℚ)≤(10:ℚ) ∧ (-10:ℚ)≤(-176165941582008224633262382092239/100000000000000000000000000000000:ℚ)

private theorem check48 : claim48 := by
  unfold claim48
  decide +kernel

def claim49 : Prop :=
  ((-1:ℚ)^4+(-1/3:ℚ)^4+(-1/3:ℚ)^4+(7/9:ℚ)^4+(8/9:ℚ)^4)=(13220/6561:ℚ) ∧
  (1797698034346503494408221085150307/20000000000000000000000000000000:ℚ)≤(4509080695869704786500562571897443/50000000000000000000000000000000:ℚ)

private theorem check49 : claim49 := by
  unfold claim49
  decide +kernel

def claim50 : Prop :=
  (1797698034346503494408221085150307/20000000000000000000000000000000:ℚ)≤(100:ℚ) ∧ (90:ℚ)≤(4509080695869704786500562571897443/50000000000000000000000000000000:ℚ)

private theorem check50 : claim50 := by
  unfold claim50
  decide +kernel

def claim51 : Prop :=
  ((-1:ℚ)^5+(-1/3:ℚ)^5+(-1/3:ℚ)^5+(7/9:ℚ)^5+(8/9:ℚ)^5)=(-3320/19683:ℚ) ∧
  (1138265126287052790806416756802813/100000000000000000000000000000000:ℚ)≤(1197571453873557707727165258324173/100000000000000000000000000000000:ℚ)

private theorem check51 : claim51 := by
  unfold claim51
  decide +kernel

def claim52 : Prop :=
  (1138265126287052790806416756802813/100000000000000000000000000000000:ℚ)≤(20:ℚ) ∧ (10:ℚ)≤(1197571453873557707727165258324173/100000000000000000000000000000000:ℚ)

private theorem check52 : claim52 := by
  unfold claim52
  decide +kernel

theorem constraints : (((((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ ((claim9 ∧ claim10) ∧ (claim11 ∧ claim12)))) ∧ (((claim13 ∧ (claim14 ∧ claim15)) ∧ (claim16 ∧ (claim17 ∧ claim18))) ∧ ((claim19 ∧ (claim20 ∧ claim21)) ∧ ((claim22 ∧ claim23) ∧ (claim24 ∧ claim25))))) ∧ ((((claim26 ∧ (claim27 ∧ claim28)) ∧ (claim29 ∧ (claim30 ∧ claim31))) ∧ ((claim32 ∧ (claim33 ∧ claim34)) ∧ ((claim35 ∧ claim36) ∧ (claim37 ∧ claim38)))) ∧ (((claim39 ∧ (claim40 ∧ claim41)) ∧ ((claim42 ∧ claim43) ∧ (claim44 ∧ claim45))) ∧ ((claim46 ∧ (claim47 ∧ claim48)) ∧ ((claim49 ∧ claim50) ∧ (claim51 ∧ claim52)))))) :=
  ⟨⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨⟨check9, check10⟩, ⟨check11, check12⟩⟩⟩⟩, ⟨⟨⟨check13, ⟨check14, check15⟩⟩, ⟨check16, ⟨check17, check18⟩⟩⟩, ⟨⟨check19, ⟨check20, check21⟩⟩, ⟨⟨check22, check23⟩, ⟨check24, check25⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check26, ⟨check27, check28⟩⟩, ⟨check29, ⟨check30, check31⟩⟩⟩, ⟨⟨check32, ⟨check33, check34⟩⟩, ⟨⟨check35, check36⟩, ⟨check37, check38⟩⟩⟩⟩, ⟨⟨⟨check39, ⟨check40, check41⟩⟩, ⟨⟨check42, check43⟩, ⟨check44, check45⟩⟩⟩, ⟨⟨check46, ⟨check47, check48⟩⟩, ⟨⟨check49, check50⟩, ⟨check51, check52⟩⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms SortedMoments.stability
#print axioms DeformLaw.roots
#print axioms DeformLaw.recover
#print axioms DeformLaw.gram
#print axioms DeformLaw.probes
#print axioms DeformLaw.mask
#print axioms DeformLaw.primitive
#print axioms DeformLaw.leading
#print axioms DeformLaw.disk
#print axioms DeformLaw.real_part
#print axioms DeformLaw.cauchy
#print axioms DeformLaw.endpoints
#print axioms DeformLaw.wall_step
#print axioms DeformLaw.count_zeros
#print axioms DeformLaw.short_ratio
#print axioms DeformLaw.shell_step
#print axioms DeformLaw.barrier
#print axioms DeformLaw.high_step
#print axioms DeformLaw.high_tail
#print axioms DeformLaw.wall_seed
#print axioms DeformLaw.large
#print axioms DeformLaw.Tables.contributions
#print axioms DeformLaw.Tables.errors
#print axioms DeformLaw.Tables.mark
#print axioms DeformLaw.PolygonPair.offset
#print axioms DeformLaw.PolygonPair.separation
