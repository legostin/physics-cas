-- Cuts, extrema and witnesses for the models listed in examples.
-- Action grammar, coverage, input calibration and interpretation are external.
import PhysicsCAS.Origin

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  0 < (3 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  (3 : ℝ) = 2 * (1 : ℝ) + (1 : ℝ) ^ 2

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  ∀ z : ℝ, (-1 : ℝ) * z ≤ (-1 : ℝ) → (1 : ℝ) ≤ z

private theorem check2 : claim2 := by
  unfold claim2
  intro z h0
  linarith

def claim3 : Prop :=
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  (-1/3 : ℝ) * (1 : ℝ) < (1 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  (-70 : ℝ) * (1 : ℝ) ≤ (210 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (-110 : ℝ) * (1 : ℝ) ≤ (330 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (-130 : ℝ) * (1 : ℝ) ≤ (390 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  (-3/5 : ℝ) * (1 : ℝ) ≤ (9/5 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (-6/5 : ℝ) * (1 : ℝ) ≤ (18/5 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  (-17/30 : ℝ) * (1 : ℝ) ≤ (17/10 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  (-47/30 : ℝ) * (1 : ℝ) ≤ (47/10 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (-43/30 : ℝ) * (1 : ℝ) ≤ (43/10 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  (-31/30 : ℝ) * (1 : ℝ) ≤ (31/10 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  (-11/5 : ℝ) * (1 : ℝ) ≤ (33/5 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  (-8/15 : ℝ) * (1 : ℝ) ≤ (8/5 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  (-21/10 : ℝ) * (1 : ℝ) ≤ (63/10 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  (-3/10 : ℝ) * (1 : ℝ) ≤ (9/10 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  (-1/25 : ℝ) * (1 : ℝ) ≤ (3/25 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  (-1250/3 : ℝ) * (1 : ℝ) ≤ (1250 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  (-210 : ℝ) * (1 : ℝ) ≤ (630 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  (-91/30 : ℝ) * (1 : ℝ) ≤ (91/10 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  (-61/30 : ℝ) * (1 : ℝ) ≤ (61/10 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  ∀ z : ℝ, (1 : ℝ) * z ≤ (1 : ℝ) → z ≤ (1 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  intro z h0
  linarith

def claim25 : Prop :=
  0 < 1 + (1/3 : ℝ)*(1 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  (0 : ℝ)*(1 : ℝ) = (0 : ℝ) * (1+(1/3 : ℝ)*(1 : ℝ))

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

def claim27 : Prop :=
  (-200000/3 : ℝ)*(1 : ℝ) = (-50000 : ℝ) * (1+(1/3 : ℝ)*(1 : ℝ))

private theorem check27 : claim27 := by
  unfold claim27
  norm_num

def claim28 : Prop :=
  ∀ z : ℝ, (-1 : ℝ) * z ≤ (-1 : ℝ) → (80151501271953992090988937682725596215154671290881956060025441187823823687668136613392364063777585163508889429670666508058994791817681/598007722355943947822407860009918555290863900763900600436155294012912570704442070100978669347328959607004307692145099330 : ℝ) * z ≤ (61/10 : ℝ) → False

private theorem check28 : claim28 := by
  unfold claim28
  intro z h0 h1
  linarith

def claim29 : Prop :=
  ∀ z : ℝ, (-1 : ℝ) * z ≤ (-1 : ℝ) → (1169928059795801535937116560222325749411065429975724216961009499304444338868456519361873621148482498726870216719751771815587000546443109/9867127418873075139069729690163656162299254362604359907196562351213057416623294156666148044230927833515571076920394138945 : ℝ) * z ≤ (61/10 : ℝ) → False

private theorem check29 : claim29 := by
  unfold claim29
  intro z h0 h1
  linarith

def claim30 : Prop :=
  0 < (4 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  (4 : ℝ) = 2 * (2 : ℝ) + (0 : ℝ) ^ 2

private theorem check31 : claim31 := by
  unfold claim31
  norm_num

def claim32 : Prop :=
  (0 : ℝ) * (1 : ℝ) < (1 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  norm_num

def claim33 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (210 : ℝ)

private theorem check33 : claim33 := by
  unfold claim33
  norm_num

def claim34 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (330 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  norm_num

def claim35 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (390 : ℝ)

private theorem check35 : claim35 := by
  unfold claim35
  norm_num

def claim36 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (9/5 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  norm_num

def claim37 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (18/5 : ℝ)

private theorem check37 : claim37 := by
  unfold claim37
  norm_num

def claim38 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (17/10 : ℝ)

private theorem check38 : claim38 := by
  unfold claim38
  norm_num

def claim39 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (47/10 : ℝ)

private theorem check39 : claim39 := by
  unfold claim39
  norm_num

def claim40 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (43/10 : ℝ)

private theorem check40 : claim40 := by
  unfold claim40
  norm_num

def claim41 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (31/10 : ℝ)

private theorem check41 : claim41 := by
  unfold claim41
  norm_num

def claim42 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (33/5 : ℝ)

private theorem check42 : claim42 := by
  unfold claim42
  norm_num

def claim43 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (8/5 : ℝ)

private theorem check43 : claim43 := by
  unfold claim43
  norm_num

def claim44 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (63/10 : ℝ)

private theorem check44 : claim44 := by
  unfold claim44
  norm_num

def claim45 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (9/10 : ℝ)

private theorem check45 : claim45 := by
  unfold claim45
  norm_num

def claim46 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (3/25 : ℝ)

private theorem check46 : claim46 := by
  unfold claim46
  norm_num

def claim47 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (1250 : ℝ)

private theorem check47 : claim47 := by
  unfold claim47
  norm_num

def claim48 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (630 : ℝ)

private theorem check48 : claim48 := by
  unfold claim48
  norm_num

def claim49 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (91/10 : ℝ)

private theorem check49 : claim49 := by
  unfold claim49
  norm_num

def claim50 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (61/10 : ℝ)

private theorem check50 : claim50 := by
  unfold claim50
  norm_num

def claim51 : Prop :=
  0 < 1 + (0 : ℝ)*(1 : ℝ)

private theorem check51 : claim51 := by
  unfold claim51
  norm_num

def claim52 : Prop :=
  (0 : ℝ)*(1 : ℝ) = (0 : ℝ) * (1+(0 : ℝ)*(1 : ℝ))

private theorem check52 : claim52 := by
  unfold claim52
  norm_num

def claim53 : Prop :=
  ∀ z : ℝ, (-1 : ℝ) * z ≤ (-1 : ℝ) → (1981242428136551694237718469057934803936744538474431132130491925137252981724255000357304342660588076375671335707336984347739692879132/21497009627174455640674792353297725843789225190859171911103621680202739469767525395786814911178492012016494720959464355 : ℝ) * z ≤ (61/10 : ℝ) → False

private theorem check53 : claim53 := by
  unfold claim53
  intro z h0 h1
  linarith

def claim54 : Prop :=
  0 < (48 : ℝ)

private theorem check54 : claim54 := by
  unfold claim54
  norm_num

def claim55 : Prop :=
  (48 : ℝ) = 2 * (6 : ℝ) + (6 : ℝ) ^ 2

private theorem check55 : claim55 := by
  unfold claim55
  norm_num

def claim56 : Prop :=
  (-3/4 : ℝ) * (1 : ℝ) < (1 : ℝ)

private theorem check56 : claim56 := by
  unfold claim56
  norm_num

def claim57 : Prop :=
  (-315/2 : ℝ) * (1 : ℝ) ≤ (210 : ℝ)

private theorem check57 : claim57 := by
  unfold claim57
  norm_num

def claim58 : Prop :=
  (-495/2 : ℝ) * (1 : ℝ) ≤ (330 : ℝ)

private theorem check58 : claim58 := by
  unfold claim58
  norm_num

def claim59 : Prop :=
  (-585/2 : ℝ) * (1 : ℝ) ≤ (390 : ℝ)

private theorem check59 : claim59 := by
  unfold claim59
  norm_num

def claim60 : Prop :=
  (-27/20 : ℝ) * (1 : ℝ) ≤ (9/5 : ℝ)

private theorem check60 : claim60 := by
  unfold claim60
  norm_num

def claim61 : Prop :=
  (-27/10 : ℝ) * (1 : ℝ) ≤ (18/5 : ℝ)

private theorem check61 : claim61 := by
  unfold claim61
  norm_num

def claim62 : Prop :=
  (-51/40 : ℝ) * (1 : ℝ) ≤ (17/10 : ℝ)

private theorem check62 : claim62 := by
  unfold claim62
  norm_num

def claim63 : Prop :=
  (-141/40 : ℝ) * (1 : ℝ) ≤ (47/10 : ℝ)

private theorem check63 : claim63 := by
  unfold claim63
  norm_num

def claim64 : Prop :=
  (-129/40 : ℝ) * (1 : ℝ) ≤ (43/10 : ℝ)

private theorem check64 : claim64 := by
  unfold claim64
  norm_num

def claim65 : Prop :=
  (-93/40 : ℝ) * (1 : ℝ) ≤ (31/10 : ℝ)

private theorem check65 : claim65 := by
  unfold claim65
  norm_num

def claim66 : Prop :=
  (-99/20 : ℝ) * (1 : ℝ) ≤ (33/5 : ℝ)

private theorem check66 : claim66 := by
  unfold claim66
  norm_num

def claim67 : Prop :=
  (-6/5 : ℝ) * (1 : ℝ) ≤ (8/5 : ℝ)

private theorem check67 : claim67 := by
  unfold claim67
  norm_num

def claim68 : Prop :=
  (-189/40 : ℝ) * (1 : ℝ) ≤ (63/10 : ℝ)

private theorem check68 : claim68 := by
  unfold claim68
  norm_num

def claim69 : Prop :=
  (-27/40 : ℝ) * (1 : ℝ) ≤ (9/10 : ℝ)

private theorem check69 : claim69 := by
  unfold claim69
  norm_num

def claim70 : Prop :=
  (-9/100 : ℝ) * (1 : ℝ) ≤ (3/25 : ℝ)

private theorem check70 : claim70 := by
  unfold claim70
  norm_num

def claim71 : Prop :=
  (-1875/2 : ℝ) * (1 : ℝ) ≤ (1250 : ℝ)

private theorem check71 : claim71 := by
  unfold claim71
  norm_num

def claim72 : Prop :=
  (-945/2 : ℝ) * (1 : ℝ) ≤ (630 : ℝ)

private theorem check72 : claim72 := by
  unfold claim72
  norm_num

def claim73 : Prop :=
  (-273/40 : ℝ) * (1 : ℝ) ≤ (91/10 : ℝ)

private theorem check73 : claim73 := by
  unfold claim73
  norm_num

def claim74 : Prop :=
  (-183/40 : ℝ) * (1 : ℝ) ≤ (61/10 : ℝ)

private theorem check74 : claim74 := by
  unfold claim74
  norm_num

def claim75 : Prop :=
  0 < 1 + (3/4 : ℝ)*(1 : ℝ)

private theorem check75 : claim75 := by
  unfold claim75
  norm_num

def claim76 : Prop :=
  (0 : ℝ)*(1 : ℝ) = (0 : ℝ) * (1+(3/4 : ℝ)*(1 : ℝ))

private theorem check76 : claim76 := by
  unfold claim76
  norm_num

def claim77 : Prop :=
  (-150000 : ℝ)*(1 : ℝ) = (-600000/7 : ℝ) * (1+(3/4 : ℝ)*(1 : ℝ))

private theorem check77 : claim77 := by
  unfold claim77
  norm_num

def claim78 : Prop :=
  ∀ z : ℝ, (-1 : ℝ) * z ≤ (-1 : ℝ) → (399995/6 : ℝ) * z ≤ (5/2 : ℝ) → False

private theorem check78 : claim78 := by
  unfold claim78
  intro z h0 h1
  linarith

def claim79 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (8000 : ℝ)

private theorem check79 : claim79 := by
  unfold claim79
  norm_num

def claim80 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (36000 : ℝ)

private theorem check80 : claim80 := by
  unfold claim80
  norm_num

def claim81 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (5/2 : ℝ)

private theorem check81 : claim81 := by
  unfold claim81
  norm_num

def claim82 : Prop :=
  (0 : ℝ) * (1 : ℝ) ≤ (67/10 : ℝ)

private theorem check82 : claim82 := by
  unfold claim82
  norm_num

theorem constraints : ((((((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) ∧ ((claim5 ∧ claim6) ∧ (claim7 ∧ (claim8 ∧ claim9)))) ∧ (((claim10 ∧ claim11) ∧ (claim12 ∧ (claim13 ∧ claim14))) ∧ ((claim15 ∧ claim16) ∧ (claim17 ∧ (claim18 ∧ claim19))))) ∧ ((((claim20 ∧ claim21) ∧ (claim22 ∧ (claim23 ∧ claim24))) ∧ ((claim25 ∧ claim26) ∧ (claim27 ∧ (claim28 ∧ claim29)))) ∧ (((claim30 ∧ claim31) ∧ (claim32 ∧ (claim33 ∧ claim34))) ∧ ((claim35 ∧ (claim36 ∧ claim37)) ∧ (claim38 ∧ (claim39 ∧ claim40)))))) ∧ (((((claim41 ∧ claim42) ∧ (claim43 ∧ (claim44 ∧ claim45))) ∧ ((claim46 ∧ claim47) ∧ (claim48 ∧ (claim49 ∧ claim50)))) ∧ (((claim51 ∧ claim52) ∧ (claim53 ∧ (claim54 ∧ claim55))) ∧ ((claim56 ∧ (claim57 ∧ claim58)) ∧ (claim59 ∧ (claim60 ∧ claim61))))) ∧ ((((claim62 ∧ claim63) ∧ (claim64 ∧ (claim65 ∧ claim66))) ∧ ((claim67 ∧ claim68) ∧ (claim69 ∧ (claim70 ∧ claim71)))) ∧ (((claim72 ∧ claim73) ∧ (claim74 ∧ (claim75 ∧ claim76))) ∧ ((claim77 ∧ (claim78 ∧ claim79)) ∧ (claim80 ∧ (claim81 ∧ claim82))))))) :=
  ⟨⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩, ⟨⟨check5, check6⟩, ⟨check7, ⟨check8, check9⟩⟩⟩⟩, ⟨⟨⟨check10, check11⟩, ⟨check12, ⟨check13, check14⟩⟩⟩, ⟨⟨check15, check16⟩, ⟨check17, ⟨check18, check19⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check20, check21⟩, ⟨check22, ⟨check23, check24⟩⟩⟩, ⟨⟨check25, check26⟩, ⟨check27, ⟨check28, check29⟩⟩⟩⟩, ⟨⟨⟨check30, check31⟩, ⟨check32, ⟨check33, check34⟩⟩⟩, ⟨⟨check35, ⟨check36, check37⟩⟩, ⟨check38, ⟨check39, check40⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨check41, check42⟩, ⟨check43, ⟨check44, check45⟩⟩⟩, ⟨⟨check46, check47⟩, ⟨check48, ⟨check49, check50⟩⟩⟩⟩, ⟨⟨⟨check51, check52⟩, ⟨check53, ⟨check54, check55⟩⟩⟩, ⟨⟨check56, ⟨check57, check58⟩⟩, ⟨check59, ⟨check60, check61⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check62, check63⟩, ⟨check64, ⟨check65, check66⟩⟩⟩, ⟨⟨check67, check68⟩, ⟨check69, ⟨check70, check71⟩⟩⟩⟩, ⟨⟨⟨check72, check73⟩, ⟨check74, ⟨check75, check76⟩⟩⟩, ⟨⟨check77, ⟨check78, check79⟩⟩, ⟨check80, ⟨check81, check82⟩⟩⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms OriginLaw.kinetic
#print axioms OriginLaw.ratio
#print axioms OriginLaw.band
#print axioms OriginLaw.monotone
#print axioms OriginLaw.gap
#print axioms OriginLaw.envelope
#print axioms OriginLaw.obstruction
#print axioms OriginLaw.common
#print axioms OriginLaw.full
#print axioms OriginLaw.suppressed
