-- Cross products, compiled conflicts and sign-complete fractional exclusions.
-- Model compilation, interval extension, locus search and planning are external.
import PhysicsCAS.Response

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, ((1 : ℝ) * z0^1 + (-1 : ℝ) * z1^1 + (1 : ℝ) * z3^1)*((1 : ℝ) * z0^2 + (-2 : ℝ) * z0^1 * z1^1 + (-1/32 : ℝ) * z0^1 + (1 : ℝ) * z1^2 + (-1/32 : ℝ) * z1^1)-((1 : ℝ) * z0^1 + (-1 : ℝ) * z1^1 + (1/32 : ℝ))*((1 : ℝ) * z0^2 + (-2 : ℝ) * z0^1 * z1^1 + (1 : ℝ) * z0^1 * z3^1 + (1 : ℝ) * z1^2 + (-1 : ℝ) * z1^1 * z2^1 + (-1 : ℝ) * z1^1 * z3^1) = ((-1/16 : ℝ) * z0^2 + (1 : ℝ) * z0^1 * z1^1 * z2^1 + (1/16 : ℝ) * z0^1 * z1^1 + (-1/16 : ℝ) * z0^1 * z3^1 + (-1 : ℝ) * z1^2 * z2^1 + (1/32 : ℝ) * z1^1 * z2^1)

private theorem check0 : claim0 := by
  unfold claim0
  intros
  ring

def claim1 : Prop :=
  ∀ z0 z1 : ℝ, (0 : ℝ) ≤ (-1/16 : ℝ) →
  (0 : ℝ) ≤ (-1/16 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 h0
  linear_combination (1 : ℝ) * h0

def claim2 : Prop :=
  (-1/16 : ℝ) < 0

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  ∀ z0 z1 : ℝ, ((3/80 : ℝ))*((-1/16 : ℝ) * z0^1)-((1/32 : ℝ))*((-3/40 : ℝ) * z0^1) = 0

private theorem check3 : claim3 := by
  unfold claim3
  intros
  ring

def claim4 : Prop :=
  ∀ z0 z1 : ℝ, (-1 : ℝ) * z0 ≤ (-1/32 : ℝ) →
  (1/32 : ℝ) * z0 ≤ (0 : ℝ) →
  (0 : ℝ) ≤ (-1/1024 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro z0 z1 h0 h1
  linear_combination (1/32 : ℝ) * h0 + (1 : ℝ) * h1

def claim5 : Prop :=
  (-1/1024 : ℝ) < 0

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  ∀ z0 z1 : ℝ, (4999/10000 : ℝ) * z0 + (-1 : ℝ) * z1 ≤ (0 : ℝ) →
  (15108193905234331/21480283332480000 : ℝ) * z0 + (4032422811924331/64440849997440000 : ℝ) * z1 ≤ (4032422811924331/128881699994880000 : ℝ) →
  (-2401123662968419011/10363571260240000000 : ℝ) * z0 + (646896308193686719/10363571260240000000 : ℝ) * z1 ≤ (-1940688924581060157/103635712602400000000 : ℝ) →
  (0 : ℝ) ≤ (-103857320427643732572470174418095634304/72535905489926514720105843277041841183 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  intro z0 z1 h0 h1 h2
  linear_combination (810444683950472792683417540291046400000/72535905489926514720105843277041841183 : ℝ) * h0 + (30603735877792925080566457340196556800000/797894960389191661921164276047460253013 : ℝ) * h1 + (71362255127642215390078869694553600000000/507751338429485603040740902939292888281 : ℝ) * h2

def claim7 : Prop :=
  (-103857320427643732572470174418095634304/72535905489926514720105843277041841183 : ℝ) < 0

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  ∀ z0 z1 : ℝ, 0 ≤ z1 →
  ((-3/2 : ℝ) * z0^1 + (-1/2 : ℝ) * z1^1 + (1/4 : ℝ)) ≠ 0 →
  (-1373472173203121/503444140605000 : ℝ) ≤ ((1 : ℝ) * z1^1 + (-1/2 : ℝ))/((-3/2 : ℝ) * z0^1 + (-1/2 : ℝ) * z1^1 + (1/4 : ℝ)) →
  ((1 : ℝ) * z1^1 + (-1/2 : ℝ))/((-3/2 : ℝ) * z0^1 + (-1/2 : ℝ) * z1^1 + (1/4 : ℝ)) ≤ (-15098454531065669/5537885546655000 : ℝ) →
  ((-7/10 : ℝ) * z0^1 + (3/10 : ℝ) * z1^1 + (9/100 : ℝ)) ≠ 0 →
  (343017666138345573/38215669022135000 : ℝ) ≤ ((1 : ℝ) * z1^1 + (3/10 : ℝ))/((-7/10 : ℝ) * z0^1 + (3/10 : ℝ) * z1^1 + (9/100 : ℝ)) →
  ((1 : ℝ) * z1^1 + (3/10 : ℝ))/((-7/10 : ℝ) * z0^1 + (3/10 : ℝ) * z1^1 + (9/100 : ℝ)) ≤ (5823202200890753/647723203765000 : ℝ) →
  False

private theorem check8 : claim8 := by
  unfold claim8
  intro z0 z1 h0 d0 l0 u0 d1 l1 u1
  all_goals rcases Response.window d0 l0 u0 with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  all_goals rcases Response.window d1 l1 u1 with ⟨h4,h5,h6⟩ | ⟨h4,h5,h6⟩
  · apply (not_le.mpr (show (-9131176834058221593668699046750/73615595804367059376818878413757 : ℝ) < 0 by norm_num))
    linear_combination (41367368500804572571479297198757/73615595804367059376818878413757 : ℝ) * h1 + (25522570487881364969421940590000/73615595804367059376818878413757 : ℝ) * h2 + (6725656815681121835917640625000/73615595804367059376818878413757 : ℝ) * h5
  · apply (not_le.mpr (show (-25588840823787829510493774106750/206410253234030174804679480274147 : ℝ) < 0 by norm_num))
    linear_combination (115953463921893310214660232259147/206410253234030174804679480274147 : ℝ) * h1 + (71560896353794665146250638640000/206410253234030174804679480274147 : ℝ) * h2 + (18895892958342199443768609375000/206410253234030174804679480274147 : ℝ) * h6
  · apply (not_le.mpr (show (-7645657601133011938588755197387/159960123637172394255267992802260 : ℝ) < 0 by norm_num))
    linear_combination (3764750414631848998977332461363/7998006181858619712763399640113 : ℝ) * h0 + (440513623029375/1373472173203121 : ℝ) * h3 + (1214481007059375/5823202200890753 : ℝ) * h5
  · apply (not_le.mpr (show (-149807517359500813678206948138889/3140834795720640694246180134222220 : ℝ) < 0 by norm_num))
    linear_combination (73868656089235801416457327891111/157041739786032034712309006711111 : ℝ) * h0 + (440513623029375/1373472173203121 : ℝ) * h3 + (23884793138834375/114339222046115191 : ℝ) * h6

def claim9 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, ((1 : ℝ) * z0^1 + (-1 : ℝ) * z1^1 + (1 : ℝ) * z3^1)*((-1 : ℝ) * z0^2 * z1^1 + (7 : ℝ) * z0^2 + (2 : ℝ) * z0^1 * z1^2 + (-447/32 : ℝ) * z0^1 * z1^1 + (-7/32 : ℝ) * z0^1 + (-1 : ℝ) * z1^3 + (225/32 : ℝ) * z1^2 + (-7/32 : ℝ) * z1^1)-((-1 : ℝ) * z0^1 * z1^1 + (7 : ℝ) * z0^1 + (1 : ℝ) * z1^2 + (-225/32 : ℝ) * z1^1 + (7/32 : ℝ))*((1 : ℝ) * z0^2 + (-2 : ℝ) * z0^1 * z1^1 + (1 : ℝ) * z0^1 * z3^1 + (1 : ℝ) * z1^2 + (-1 : ℝ) * z1^1 * z2^1 + (-1 : ℝ) * z1^1 * z3^1) = ((1/16 : ℝ) * z0^2 * z1^1 + (-7/16 : ℝ) * z0^2 + (-1 : ℝ) * z0^1 * z1^2 * z2^1 + (-1/16 : ℝ) * z0^1 * z1^2 + (7 : ℝ) * z0^1 * z1^1 * z2^1 + (1/16 : ℝ) * z0^1 * z1^1 * z3^1 + (7/16 : ℝ) * z0^1 * z1^1 + (-7/16 : ℝ) * z0^1 * z3^1 + (1 : ℝ) * z1^3 * z2^1 + (-225/32 : ℝ) * z1^2 * z2^1 + (7/32 : ℝ) * z1^1 * z2^1)

private theorem check9 : claim9 := by
  unfold claim9
  intros
  ring

def claim10 : Prop :=
  ∀ z0 z1 : ℝ, (0 : ℝ) ≤ (-1/16 : ℝ) →
  (0 : ℝ) ≤ (-1/16 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  intro z0 z1 h0
  linear_combination (1 : ℝ) * h0

def claim11 : Prop :=
  (-1/16 : ℝ) < 0

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  ∀ z0 z1 : ℝ, ((3/80 : ℝ))*((1/16 : ℝ) * z0^2 + (-7/16 : ℝ) * z0^1)-((-1/32 : ℝ) * z0^1 + (7/32 : ℝ))*((-3/40 : ℝ) * z0^1) = 0

private theorem check12 : claim12 := by
  unfold claim12
  intros
  ring

def claim13 : Prop :=
  ∀ z0 z1 : ℝ, (-1 : ℝ) * z0 ≤ (-1/32 : ℝ) →
  (7/32 : ℝ) * z0 ≤ (0 : ℝ) →
  (0 : ℝ) ≤ (-7/1024 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  intro z0 z1 h0 h1
  linear_combination (7/32 : ℝ) * h0 + (1 : ℝ) * h1

def claim14 : Prop :=
  (-7/1024 : ℝ) < 0

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  ∀ z0 z1 : ℝ, (4999/10000 : ℝ) * z0 + (-1 : ℝ) * z1 ≤ (0 : ℝ) →
  (4950363/1280000 : ℝ) * z0 + (440121/1280000 : ℝ) * z1 ≤ (440121/2560000 : ℝ) →
  (-1168623981/800000000 : ℝ) * z0 + (314988849/800000000 : ℝ) * z1 ≤ (-944966547/8000000000 : ℝ) →
  (0 : ℝ) ≤ (-68255111805681024/47558508372598123 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  intro z0 z1 h0 h1 h2
  linear_combination (1595878863795200000/142675525117794369 : ℝ) * h0 + (10956919795916800000/1569430776295738059 : ℝ) * h1 + (200548052864000000000/8988558082421045247 : ℝ) * h2

def claim16 : Prop :=
  (-68255111805681024/47558508372598123 : ℝ) < 0

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  ∀ z0 z1 : ℝ, 0 ≤ z1 →
  ((-3/2 : ℝ) * z0^1 + (-1/2 : ℝ) * z1^1 + (1/4 : ℝ)) ≠ 0 →
  (-150011/55000 : ℝ) ≤ ((1 : ℝ) * z1^1 + (-1/2 : ℝ))/((-3/2 : ℝ) * z0^1 + (-1/2 : ℝ) * z1^1 + (1/4 : ℝ)) →
  ((1 : ℝ) * z1^1 + (-1/2 : ℝ))/((-3/2 : ℝ) * z0^1 + (-1/2 : ℝ) * z1^1 + (1/4 : ℝ)) ≤ (-149989/55000 : ℝ) →
  ((-7/10 : ℝ) * z0^1 + (3/10 : ℝ) * z1^1 + (9/100 : ℝ)) ≠ 0 →
  (2649941/295000 : ℝ) ≤ ((1 : ℝ) * z1^1 + (3/10 : ℝ))/((-7/10 : ℝ) * z0^1 + (3/10 : ℝ) * z1^1 + (9/100 : ℝ)) →
  ((1 : ℝ) * z1^1 + (3/10 : ℝ))/((-7/10 : ℝ) * z0^1 + (3/10 : ℝ) * z1^1 + (9/100 : ℝ)) ≤ (2650059/295000 : ℝ) →
  False

private theorem check17 : claim17 := by
  unfold claim17
  intro z0 z1 h0 d0 l0 u0 d1 l1 u1
  all_goals rcases Response.window d0 l0 u0 with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  all_goals rcases Response.window d1 l1 u1 with ⟨h4,h5,h6⟩ | ⟨h4,h5,h6⟩
  · apply (not_le.mpr (show (-13750486750/110912063117 : ℝ) < 0 by norm_num))
    linear_combination (62327648117/110912063117 : ℝ) * h1 + (38443790000/110912063117 : ℝ) * h2 + (10140625000/110912063117 : ℝ) * h5
  · apply (not_le.mpr (show (-13749513250/110905893133 : ℝ) < 0 by norm_num))
    linear_combination (26710132057/47531097057 : ℝ) * h1 + (115324880000/332717679399 : ℝ) * h2 + (10140625000/110905893133 : ℝ) * h6
  · apply (not_le.mpr (show (-42217098539/883417779220 : ℝ) < 0 by norm_num))
    linear_combination (62343025633/132512666883 : ℝ) * h0 + (48125/150011 : ℝ) * h3 + (184375/883353 : ℝ) * h5
  · apply (not_le.mpr (show (-379914800649/7950405987020 : ℝ) < 0 by norm_num))
    linear_combination (187017054351/397520299351 : ℝ) * h0 + (48125/150011 : ℝ) * h3 + (553125/2649941 : ℝ) * h6

def claim18 : Prop :=
  ∀ z0 z1 : ℝ, ((1 : ℝ) * z0^1 + (-1 : ℝ) * z1^1 + (1/32 : ℝ))*((-1 : ℝ) * z0^2 * z1^1 + (7 : ℝ) * z0^2 + (2 : ℝ) * z0^1 * z1^2 + (-447/32 : ℝ) * z0^1 * z1^1 + (-7/32 : ℝ) * z0^1 + (-1 : ℝ) * z1^3 + (225/32 : ℝ) * z1^2 + (-7/32 : ℝ) * z1^1)-((-1 : ℝ) * z0^1 * z1^1 + (7 : ℝ) * z0^1 + (1 : ℝ) * z1^2 + (-225/32 : ℝ) * z1^1 + (7/32 : ℝ))*((1 : ℝ) * z0^2 + (-2 : ℝ) * z0^1 * z1^1 + (-1/32 : ℝ) * z0^1 + (1 : ℝ) * z1^2 + (-1/32 : ℝ) * z1^1) = ((0 : ℝ))

private theorem check18 : claim18 := by
  unfold claim18
  intros
  ring

def claim19 : Prop :=
  ∀ z0 z1 : ℝ, ((1 : ℝ) * z0^1 + (-1 : ℝ) * z1^1 + (1/32 : ℝ))*((-1 : ℝ) * z0^2 * z1^1 + (7 : ℝ) * z0^2 + (2 : ℝ) * z0^1 * z1^2 + (-447/32 : ℝ) * z0^1 * z1^1 + (-7/32 : ℝ) * z0^1 + (-1 : ℝ) * z1^3 + (225/32 : ℝ) * z1^2 + (-7/32 : ℝ) * z1^1)-((-1 : ℝ) * z0^1 * z1^1 + (7 : ℝ) * z0^1 + (1 : ℝ) * z1^2 + (-225/32 : ℝ) * z1^1 + (7/32 : ℝ))*((1 : ℝ) * z0^2 + (-2 : ℝ) * z0^1 * z1^1 + (-1/32 : ℝ) * z0^1 + (1 : ℝ) * z1^2 + (-1/32 : ℝ) * z1^1) = 0

private theorem check19 : claim19 := by
  unfold claim19
  intros
  ring

def claim20 : Prop :=
  ∀ z0 z1 : ℝ, ((1/32 : ℝ))*((1/16 : ℝ) * z0^2 + (-7/16 : ℝ) * z0^1)-((-1/32 : ℝ) * z0^1 + (7/32 : ℝ))*((-1/16 : ℝ) * z0^1) = 0

private theorem check20 : claim20 := by
  unfold claim20
  intros
  ring

def claim21 : Prop :=
  ∀ z0 z1 : ℝ, ((0 : ℝ)) = 0

private theorem check21 : claim21 := by
  unfold claim21
  intros
  ring

def claim22 : Prop :=
  ∀ z0 z1 : ℝ, (4500099/1100000 : ℝ) * z0 + (400033/1100000 : ℝ) * z1 ≤ (400033/2200000 : ℝ) →
  (4999/10000 : ℝ) * z0 + (-1 : ℝ) * z1 ≤ (0 : ℝ) →
  (-27824587/4425000 : ℝ) * z0 + (2499941/1475000 : ℝ) * z1 ≤ (-7499823/14750000 : ℝ) →
  (0 : ℝ) ≤ (-9215100724137067648/6419402515541134321 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  intro z0 z1 h0 h1 h2
  linear_combination (42372748848848000000/6419402515541134321 : ℝ) * h0 + (71809118390156800000/6419402515541134321 : ℝ) * h1 + (33276534516636000000/6419402515541134321 : ℝ) * h2

def claim23 : Prop :=
  (-9215100724137067648/6419402515541134321 : ℝ) < 0

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

theorem constraints : ((((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ (claim9 ∧ (claim10 ∧ claim11)))) ∧ (((claim12 ∧ (claim13 ∧ claim14)) ∧ (claim15 ∧ (claim16 ∧ claim17))) ∧ ((claim18 ∧ (claim19 ∧ claim20)) ∧ (claim21 ∧ (claim22 ∧ claim23))))) :=
  ⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨check9, ⟨check10, check11⟩⟩⟩⟩, ⟨⟨⟨check12, ⟨check13, check14⟩⟩, ⟨check15, ⟨check16, check17⟩⟩⟩, ⟨⟨check18, ⟨check19, check20⟩⟩, ⟨check21, ⟨check22, check23⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Response.window
#print axioms Response.equal
#print axioms Response.product
#print axioms Response.cone
#print axioms Response.detune
#print axioms Response.slope
