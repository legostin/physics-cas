-- General transfer lemmas and representative scalar checks. The observations,
-- construction of the domain, full tree and matrix tests are external.
import PhysicsCAS.Predict

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  2*(1037529937/142200000 : ℝ) = (467/10 : ℝ)*(126/5 : ℝ)*(1037529937/83673324000 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  ∀ s t : ℝ, 1/(7600 : ℝ) ≤ s → (1015186273697046134503076194742130454930234464927139157066324603457694552588634907382177/34051519435576897568672881959901558489021745747510391746652703500000000000000000000000 : ℝ)*s ≤ t → s*t ≤ (506357355394612443026898672970223032491995981256102660995906250000000000000000000000000000000000000/163775666914736977676692587218914387863309004948320694294002596249742566432009901685295145558904413545279 : ℝ) → (1/7600 : ℝ) ≤ s ∧ s ≤ (3/7600 : ℝ) ∧ (29/7600 : ℝ) ≤ t ∧ t ≤ (179/7600 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro s t a b c
  have d := MixingLaw.box (T := (7600 : ℝ)) (by norm_num) a (by norm_num) b c
  have f : (1015186273697046134503076194742130454930234464927139157066324603457694552588634907382177/34051519435576897568672881959901558489021745747510391746652703500000000000000000000000 : ℝ)*s^2 ≤ (1015186273697046134503076194742130454930234464927139157066324603457694552588634907382177/34051519435576897568672881959901558489021745747510391746652703500000000000000000000000 : ℝ)*(3/7600 : ℝ)^2 := d.2.2.1.trans (by norm_num)
  exact ⟨le_trans (by norm_num) a, le_of_sq_le_sq (le_of_mul_le_mul_left f (by norm_num)) (by norm_num),
    le_trans (by norm_num) d.1, d.2.1.trans (by norm_num)⟩

def claim2 : Prop :=
  (-1 : ℝ)^2+(0 : ℝ)^2=1

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  (-1 : ℝ)*(-1 : ℝ)+(0 : ℝ)*(0 : ℝ)=1

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  (-1 : ℝ)*(-1 : ℝ)+(0 : ℝ)*(1/27 : ℝ)=1

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  (0 : ℝ)^2+(1 : ℝ)^2=1

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  (0 : ℝ)*(-1/14 : ℝ)+(1 : ℝ)*(1 : ℝ)=1

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (0 : ℝ)*(1/14 : ℝ)+(1 : ℝ)*(1 : ℝ)=1

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (1 : ℝ)^2+(0 : ℝ)^2=1

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  (1 : ℝ)*(1 : ℝ)+(0 : ℝ)*(1/27 : ℝ)=1

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (1 : ℝ)*(1 : ℝ)+(0 : ℝ)*(0 : ℝ)=1

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  (-166581799365 : ℝ) + (424300631040 : ℝ) + (-284673829440 : ℝ) + (28914215616 : ℝ) + (-1959217851 : ℝ) = 0

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  (-166581799365 : ℝ)*(-228/5 : ℝ) + (424300631040 : ℝ)*(11/20 : ℝ) + (-284673829440 : ℝ)*(507/20 : ℝ) + (28914215616 : ℝ)*(647/4 : ℝ) + (-1959217851 : ℝ)*(2700 : ℝ) = 0

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  (4385153344 : ℝ) + (-4385153344 : ℝ) = 0

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  (-40485178391 : ℝ) + (255263710432 : ℝ) + (-826012320806 : ℝ) + (652117659482 : ℝ) + (123224894953 : ℝ) + (-164108765670 : ℝ) = 0

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  (-40485178391 : ℝ)*(-228/5 : ℝ) + (255263710432 : ℝ)*(11/20 : ℝ) + (-826012320806 : ℝ)*(507/20 : ℝ) + (652117659482 : ℝ)*(3047/10 : ℝ) + (123224894953 : ℝ)*(4193/2 : ℝ) + (-164108765670 : ℝ)*(5339/2 : ℝ) = 0

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  (326943735133 : ℝ) + (-326943735133 : ℝ) = 0

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  (-423416349818 : ℝ) + (618860867152 : ℝ) + (-196606305865 : ℝ) + (3289132848 : ℝ) + (-2127344317 : ℝ) = 0

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  (-423416349818 : ℝ)*(-228/5 : ℝ) + (618860867152 : ℝ)*(11/20 : ℝ) + (-196606305865 : ℝ)*(393/5 : ℝ) + (3289132848 : ℝ)*(3047/10 : ℝ) + (-2127344317 : ℝ)*(2443 : ℝ) = 0

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

theorem constraints : ((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ (claim7 ∧ claim8)))) ∧ (((claim9 ∧ claim10) ∧ (claim11 ∧ (claim12 ∧ claim13))) ∧ ((claim14 ∧ claim15) ∧ (claim16 ∧ (claim17 ∧ claim18))))) :=
  ⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, ⟨check7, check8⟩⟩⟩⟩, ⟨⟨⟨check9, check10⟩, ⟨check11, ⟨check12, check13⟩⟩⟩, ⟨⟨check14, check15⟩, ⟨check16, ⟨check17, check18⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms PredictLaw.change
#print axioms PredictLaw.observed
#print axioms PredictLaw.midpoint
#print axioms PredictLaw.bisect
#print axioms PredictLaw.offsets
#print axioms PredictLaw.contrast
#print axioms PredictLaw.bracket
#print axioms PredictLaw.triangle
#print axioms PredictLaw.cover
#print axioms PredictLaw.affine
#print axioms MixingLaw.schur
#print axioms MixingLaw.chord
#print axioms MixingLaw.endpoint
#print axioms MixingLaw.speed
#print axioms MixingLaw.velocity
#print axioms MixingLaw.product
#print axioms MixingLaw.box
#print axioms MixingLaw.absorb
#print axioms MixingLaw.separate
