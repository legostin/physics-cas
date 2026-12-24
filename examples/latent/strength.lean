-- Certificates for the compiled inequalities and normal equations. Branch coverage,
-- physical interpretation, data and coordinate conversion are external.
import PhysicsCAS.Latent

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z0 + (1 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (-1 : ℝ) →
  (799/100 : ℝ) * z0 + (-199/100 : ℝ) * z1 + (801/100 : ℝ) * z2 ≤ (0 : ℝ) →
  (2699/100 : ℝ) * z0 + (-1399/100 : ℝ) * z1 + (4501/100 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1101/100 : ℝ) * z0 + (-199/100 : ℝ) * z1 + (-3299/100 : ℝ) * z2 ≤ (0 : ℝ) →
  (0 : ℝ) ≤ (-6977/9277 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 h0 h1 h2 h3
  linear_combination (6977/9277 : ℝ) * h0 + (1300/9277 : ℝ) * h1 + (200/9277 : ℝ) * h2 + (800/9277 : ℝ) * h3

def claim1 : Prop :=
  (-6977/9277 : ℝ) < 0

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z0 + (1 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (-1 : ℝ) →
  (399/100 : ℝ) * z0 + (-899/100 : ℝ) * z1 + (1299/100 : ℝ) * z2 ≤ (0 : ℝ) →
  (2699/100 : ℝ) * z0 + (-1399/100 : ℝ) * z1 + (4499/100 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1101/100 : ℝ) * z0 + (-199/100 : ℝ) * z1 + (-3301/100 : ℝ) * z2 ≤ (0 : ℝ) →
  (0 : ℝ) ≤ (-202757/227057 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 z1 z2 h0 h1 h2 h3
  linear_combination (202757/227057 : ℝ) * h0 + (2600/227057 : ℝ) * h1 + (11350/227057 : ℝ) * h2 + (10350/227057 : ℝ) * h3

def claim3 : Prop :=
  (-202757/227057 : ℝ) < 0

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z0 + (-1 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (-1 : ℝ) →
  (799/100 : ℝ) * z0 + (-201/100 : ℝ) * z1 + (801/100 : ℝ) * z2 ≤ (0 : ℝ) →
  (-401/100 : ℝ) * z0 + (899/100 : ℝ) * z1 + (-1299/100 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1101/100 : ℝ) * z0 + (-201/100 : ℝ) * z1 + (-3299/100 : ℝ) * z2 ≤ (0 : ℝ) →
  (0 : ℝ) ≤ (-174247/249547 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro z0 z1 z2 h0 h1 h2 h3
  linear_combination (174247/249547 : ℝ) * h0 + (41900/249547 : ℝ) * h1 + (29600/249547 : ℝ) * h2 + (3800/249547 : ℝ) * h3

def claim5 : Prop :=
  (-174247/249547 : ℝ) < 0

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-1 : ℝ) * z0 + (-1 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (-1 : ℝ) →
  (1199/100 : ℝ) * z0 + (199/100 : ℝ) * z1 + (2199/100 : ℝ) * z2 ≤ (0 : ℝ) →
  (-401/100 : ℝ) * z0 + (899/100 : ℝ) * z1 + (-1301/100 : ℝ) * z2 ≤ (0 : ℝ) →
  (2699/100 : ℝ) * z0 + (-1401/100 : ℝ) * z1 + (4499/100 : ℝ) * z2 ≤ (0 : ℝ) →
  (0 : ℝ) ≤ (-35519/43619 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  intro z0 z1 z2 h0 h1 h2 h3
  linear_combination (35519/43619 : ℝ) * h0 + (2700/43619 : ℝ) * h1 + (4600/43619 : ℝ) * h2 + (800/43619 : ℝ) * h3

def claim7 : Prop :=
  (-35519/43619 : ℝ) < 0

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (1 : ℝ) * z1 + (-2 : ℝ) * z2 ≤ (-1 : ℝ) →
  (801/100 : ℝ) * z0 + (-199/100 : ℝ) * z1 + (801/100 : ℝ) * z2 + (-1 : ℝ) * z3 ≤ (0 : ℝ) →
  (2701/100 : ℝ) * z0 + (-1399/100 : ℝ) * z1 + (4501/100 : ℝ) * z2 + (-16 : ℝ) * z3 ≤ (0 : ℝ) →
  (-1099/100 : ℝ) * z0 + (-199/100 : ℝ) * z1 + (-3299/100 : ℝ) * z2 + (10 : ℝ) * z3 ≤ (0 : ℝ) →
  (0 : ℝ) ≤ (-12257/39397 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  intro z0 z1 z2 z3 h0 h1 h2 h3 h4
  linear_combination (24540/39397 : ℝ) * h0 + (12257/39397 : ℝ) * h1 + (1937/78794 : ℝ) * h2 + (2361/157588 : ℝ) * h3 + (4165/157588 : ℝ) * h4

def claim9 : Prop :=
  (-12257/39397 : ℝ) < 0

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-1 : ℝ) * z0 + (1 : ℝ) * z1 + (-2 : ℝ) * z2 ≤ (-1 : ℝ) →
  (401/100 : ℝ) * z0 + (-899/100 : ℝ) * z1 + (1299/100 : ℝ) * z2 + (-9 : ℝ) * z3 ≤ (0 : ℝ) →
  (2701/100 : ℝ) * z0 + (-1399/100 : ℝ) * z1 + (4499/100 : ℝ) * z2 + (-16 : ℝ) * z3 ≤ (0 : ℝ) →
  (-1099/100 : ℝ) * z0 + (-199/100 : ℝ) * z1 + (-3301/100 : ℝ) * z2 + (10 : ℝ) * z3 ≤ (0 : ℝ) →
  (-1 : ℝ) * z3 ≤ (-202751/203051 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  intro z0 z1 z2 z3 h0 h1 h2 h3
  linear_combination (202751/203051 : ℝ) * h0 + (13041/203051 : ℝ) * h1 + (5972/203051 : ℝ) * h2 + (987/203051 : ℝ) * h3

def claim11 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (1 : ℝ) * z0 + (-1 : ℝ) * z1 + (2 : ℝ) * z2 ≤ (1 : ℝ) →
  (-399/100 : ℝ) * z0 + (901/100 : ℝ) * z1 + (-1301/100 : ℝ) * z2 + (9 : ℝ) * z3 ≤ (0 : ℝ) →
  (-2699/100 : ℝ) * z0 + (1401/100 : ℝ) * z1 + (-4501/100 : ℝ) * z2 + (16 : ℝ) * z3 ≤ (0 : ℝ) →
  (1101/100 : ℝ) * z0 + (201/100 : ℝ) * z1 + (3299/100 : ℝ) * z2 + (-10 : ℝ) * z3 ≤ (0 : ℝ) →
  (1 : ℝ) * z3 ≤ (203249/202949 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  intro z0 z1 z2 z3 h0 h1 h2 h3
  linear_combination (203249/202949 : ℝ) * h0 + (12959/202949 : ℝ) * h1 + (6028/202949 : ℝ) * h2 + (1013/202949 : ℝ) * h3

def claim12 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-1 : ℝ) * z1 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (1 : ℝ) * z1 + (-2 : ℝ) * z2 ≤ (-1 : ℝ) →
  (1201/100 : ℝ) * z0 + (199/100 : ℝ) * z1 + (2199/100 : ℝ) * z2 + (-4 : ℝ) * z3 ≤ (0 : ℝ) →
  (-399/100 : ℝ) * z0 + (899/100 : ℝ) * z1 + (-1301/100 : ℝ) * z2 + (9 : ℝ) * z3 ≤ (0 : ℝ) →
  (1101/100 : ℝ) * z0 + (199/100 : ℝ) * z1 + (3299/100 : ℝ) * z2 + (-10 : ℝ) * z3 ≤ (0 : ℝ) →
  (0 : ℝ) ≤ (-74824/239723 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  intro z0 z1 z2 z3 h0 h1 h2 h3 h4
  linear_combination (149799/239723 : ℝ) * h0 + (74824/239723 : ℝ) * h1 + (4843/239723 : ℝ) * h2 + (6418/239723 : ℝ) * h3 + (349/21793 : ℝ) * h4

def claim13 : Prop :=
  (-74824/239723 : ℝ) < 0

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (1 : ℝ) * z1 + (-2 : ℝ) * z2 ≤ (-1 : ℝ) →
  (799/100 : ℝ) * z0 + (-199/100 : ℝ) * z1 + (801/100 : ℝ) * z2 + (-1 : ℝ) * z3 ≤ (0 : ℝ) →
  (2699/100 : ℝ) * z0 + (-1399/100 : ℝ) * z1 + (4501/100 : ℝ) * z2 + (-16 : ℝ) * z3 ≤ (0 : ℝ) →
  (-1101/100 : ℝ) * z0 + (-199/100 : ℝ) * z1 + (-3299/100 : ℝ) * z2 + (10 : ℝ) * z3 ≤ (0 : ℝ) →
  (0 : ℝ) ≤ (-6112/19623 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  intro z0 z1 z2 z3 h0 h1 h2 h3 h4
  linear_combination (12211/19623 : ℝ) * h0 + (6112/19623 : ℝ) * h1 + (325/13082 : ℝ) * h2 + (1175/78492 : ℝ) * h3 + (2075/78492 : ℝ) * h4

def claim15 : Prop :=
  (-6112/19623 : ℝ) < 0

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-1 : ℝ) * z0 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (1 : ℝ) * z1 + (-2 : ℝ) * z2 ≤ (-1 : ℝ) →
  (799/100 : ℝ) * z0 + (-199/100 : ℝ) * z1 + (799/100 : ℝ) * z2 + (-1 : ℝ) * z3 ≤ (0 : ℝ) →
  (2699/100 : ℝ) * z0 + (-1399/100 : ℝ) * z1 + (4499/100 : ℝ) * z2 + (-16 : ℝ) * z3 ≤ (0 : ℝ) →
  (-1101/100 : ℝ) * z0 + (-199/100 : ℝ) * z1 + (-3301/100 : ℝ) * z2 + (10 : ℝ) * z3 ≤ (0 : ℝ) →
  (0 : ℝ) ≤ (-24415/85163 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  intro z0 z1 z2 z3 h0 h1 h2 h3 h4
  linear_combination (48948/85163 : ℝ) * h0 + (24415/85163 : ℝ) * h1 + (21087/170326 : ℝ) * h2 + (311/340652 : ℝ) * h3 + (4715/340652 : ℝ) * h4

def claim17 : Prop :=
  (-24415/85163 : ℝ) < 0

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-1 : ℝ) * z1 ≤ (0 : ℝ) →
  (1 : ℝ) * z2 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (1 : ℝ) * z1 + (-2 : ℝ) * z2 ≤ (-1 : ℝ) →
  (-401/100 : ℝ) * z0 + (899/100 : ℝ) * z1 + (-1299/100 : ℝ) * z2 + (9 : ℝ) * z3 ≤ (0 : ℝ) →
  (2699/100 : ℝ) * z0 + (-1401/100 : ℝ) * z1 + (4501/100 : ℝ) * z2 + (-16 : ℝ) * z3 ≤ (0 : ℝ) →
  (0 : ℝ) ≤ (-715/2242 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  intro z0 z1 z2 z3 h0 h1 h2 h3 h4
  linear_combination (393/1121 : ℝ) * h0 + (641/2242 : ℝ) * h1 + (715/2242 : ℝ) * h2 + (32/1121 : ℝ) * h3 + (18/1121 : ℝ) * h4

def claim19 : Prop :=
  (-715/2242 : ℝ) < 0

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-1 : ℝ) * z0 ≤ (0 : ℝ) →
  (-1 : ℝ) * z1 ≤ (0 : ℝ) →
  (-1 : ℝ) * z0 + (1 : ℝ) * z1 + (-2 : ℝ) * z2 ≤ (-1 : ℝ) →
  (1199/100 : ℝ) * z0 + (199/100 : ℝ) * z1 + (2199/100 : ℝ) * z2 + (-4 : ℝ) * z3 ≤ (0 : ℝ) →
  (-401/100 : ℝ) * z0 + (899/100 : ℝ) * z1 + (-1301/100 : ℝ) * z2 + (9 : ℝ) * z3 ≤ (0 : ℝ) →
  (0 : ℝ) ≤ (-14587/46335 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  intro z0 z1 z2 z3 h0 h1 h2 h3 h4
  linear_combination (3787/46335 : ℝ) * h0 + (25361/46335 : ℝ) * h1 + (14587/46335 : ℝ) * h2 + (120/3089 : ℝ) * h3 + (160/9267 : ℝ) * h4

def claim21 : Prop :=
  (-14587/46335 : ℝ) < 0

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  (23203/2900 : ℝ)*(-101380/203051 : ℝ) + (-5797/2900 : ℝ)*(-101809/203051 : ℝ) + (23197/2900 : ℝ)*(101311/203051 : ℝ) = (202751/203051 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  (60861/5075 : ℝ)*(-101380/203051 : ℝ) + (10111/5075 : ℝ)*(-101809/203051 : ℝ) + (111689/5075 : ℝ)*(101311/203051 : ℝ) = (811004/203051 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  (401/100 : ℝ)*(-101380/203051 : ℝ) + (-899/100 : ℝ)*(-101809/203051 : ℝ) + (1299/100 : ℝ)*(101311/203051 : ℝ) = (1824759/203051 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  (2701/100 : ℝ)*(-101380/203051 : ℝ) + (-1399/100 : ℝ)*(-101809/203051 : ℝ) + (4499/100 : ℝ)*(101311/203051 : ℝ) = (3244016/203051 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  (1099/100 : ℝ)*(-101380/203051 : ℝ) + (199/100 : ℝ)*(-101809/203051 : ℝ) + (3301/100 : ℝ)*(101311/203051 : ℝ) = (2027510/203051 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

theorem constraints : ((((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ ((claim9 ∧ claim10) ∧ (claim11 ∧ claim12)))) ∧ (((claim13 ∧ (claim14 ∧ claim15)) ∧ ((claim16 ∧ claim17) ∧ (claim18 ∧ claim19))) ∧ ((claim20 ∧ (claim21 ∧ claim22)) ∧ ((claim23 ∧ claim24) ∧ (claim25 ∧ claim26))))) :=
  ⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨⟨check9, check10⟩, ⟨check11, check12⟩⟩⟩⟩, ⟨⟨⟨check13, ⟨check14, check15⟩⟩, ⟨⟨check16, check17⟩, ⟨check18, check19⟩⟩⟩, ⟨⟨check20, ⟨check21, check22⟩⟩, ⟨⟨check23, check24⟩, ⟨check25, check26⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Latent.projection
#print axioms Latent.blind
#print axioms Latent.interval
#print axioms Latent.interpolate
