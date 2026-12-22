-- Propagated trajectories, compiled bands and separating inequalities.
-- Python checks row compilation, combinatorial coverage and the general moment scan.
import PhysicsCAS.Transport

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 : ℝ, (-3/25 : ℝ) * z0 + (33/400 : ℝ) * z1 ≤ (-182159/4000000 : ℝ) →
  (3/25 : ℝ) * z0 + (-1/400 : ℝ) * z1 ≤ (94203/800000 : ℝ) →
  (3/25 : ℝ) * z0 + (-57/400 : ℝ) * z2 ≤ (161791/4000000 : ℝ) →
  (-3/25 : ℝ) * z0 + (1/16 : ℝ) * z2 ≤ (-68347/800000 : ℝ) →
  (0 : ℝ) ≤ (-4549/14250000 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 h0 h1 h2 h3
  linear_combination (1/57 : ℝ) * h0 + (11/19 : ℝ) * h1 + (25/57 : ℝ) * h2 + (1 : ℝ) * h3

def claim1 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 : ℝ, (33/4000 : ℝ) * z0 + (-33/160000 : ℝ) * z1 + (-33/3200000 : ℝ) * z2 ≤ (512191/4000000 : ℝ) →
  (-1/4000 : ℝ) * z0 + (1/160000 : ℝ) * z1 + (1/3200000 : ℝ) * z2 ≤ (-96187/800000 : ℝ) →
  (0 : ℝ) ≤ (-1919833/16500000 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 z2 z3 z4 z5 z6 h0 h1
  linear_combination (1/33 : ℝ) * h0 + (1 : ℝ) * h1

def claim2 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 : ℝ, (-3/25 : ℝ) * z0 + (33/160000 : ℝ) * z1 + (33/3200000 : ℝ) * z2 ≤ (-512159/4000000 : ℝ) →
  (3/25 : ℝ) * z0 + (-1/160000 : ℝ) * z1 + (-1/3200000 : ℝ) * z2 ≤ (96203/800000 : ℝ) →
  (3/25 : ℝ) * z0 + (-9/10000 : ℝ) * z1 + (-9/100000 : ℝ) * z2 ≤ (8569/62500 : ℝ) →
  (-3/25 : ℝ) * z0 + (3/625 : ℝ) * z1 + (3/3125 : ℝ) * z2 ≤ (-8159/50000 : ℝ) →
  (0 : ℝ) ≤ (-2294409/16000000 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 z1 z2 z3 z4 z5 z6 h0 h1 h2 h3
  linear_combination (1521/32 : ℝ) * h0 + (1041/32 : ℝ) * h1 + (16 : ℝ) * h2 + (1 : ℝ) * h3

def claim3 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 : ℝ, (-3/25 : ℝ) * z0 + (-33/4000 : ℝ) * z1 + (33/3200000 : ℝ) * z2 ≤ (-512159/4000000 : ℝ) →
  (3/25 : ℝ) * z0 + (1/4000 : ℝ) * z1 + (-1/3200000 : ℝ) * z2 ≤ (96203/800000 : ℝ) →
  (3/25 : ℝ) * z0 + (9/500 : ℝ) * z1 + (-9/100000 : ℝ) * z2 ≤ (8569/62500 : ℝ) →
  (-3/25 : ℝ) * z0 + (-6/125 : ℝ) * z1 + (3/3125 : ℝ) * z2 ≤ (-8159/50000 : ℝ) →
  (0 : ℝ) ≤ (-101731/48000000 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro z0 z1 z2 z3 z4 z5 z6 h0 h1 h2 h3
  linear_combination (2267/96 : ℝ) * h0 + (361/32 : ℝ) * h1 + (40/3 : ℝ) * h2 + (1 : ℝ) * h3

def claim4 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 : ℝ, (-3/25 : ℝ) * z0 + (-33/4000 : ℝ) * z1 + (33/160000 : ℝ) * z2 ≤ (-512159/4000000 : ℝ) →
  (3/25 : ℝ) * z0 + (1/4000 : ℝ) * z1 + (-1/160000 : ℝ) * z2 ≤ (96203/800000 : ℝ) →
  (3/25 : ℝ) * z0 + (9/500 : ℝ) * z1 + (-9/10000 : ℝ) * z2 ≤ (8569/62500 : ℝ) →
  (-3/25 : ℝ) * z0 + (-57/800 : ℝ) * z1 + (57/6400 : ℝ) * z2 ≤ (-731759/4000000 : ℝ) →
  (0 : ℝ) ≤ (-30089/96000000 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro z0 z1 z2 z3 z4 z5 z6 h0 h1 h2 h3
  linear_combination (5041/192 : ℝ) * h0 + (731/64 : ℝ) * h1 + (95/6 : ℝ) * h2 + (1 : ℝ) * h3

def claim5 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (-3/25 : ℝ) * z0 + (-33/4000 : ℝ) * z1 + (33/160000 : ℝ) * z2 + (33/3200000 : ℝ) * z3 ≤ (-512159/4000000 : ℝ) →
  (17/100 : ℝ) * z0 + (37/4000 : ℝ) * z1 + (-37/160000 : ℝ) * z2 + (-37/3200000 : ℝ) * z3 ≤ (4646469/26000000 : ℝ) →
  (-3/25 : ℝ) * z0 + (-1/4000 : ℝ) * z1 + (1/160000 : ℝ) * z2 + (1/3200000 : ℝ) * z3 ≤ (-96187/800000 : ℝ) →
  (0 : ℝ) ≤ (-751069/760500000 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  intro z0 z1 z2 z3 h0 h1 h2
  linear_combination (427/117 : ℝ) * h0 + (128/39 : ℝ) * h1 + (1 : ℝ) * h2

def claim6 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, (-3/25 : ℝ) * z0 + (-33/4000 : ℝ) * z1 + (33/160000 : ℝ) * z2 + (33/3200000 : ℝ) * z3 ≤ (-512159/4000000 : ℝ) →
  (17/100 : ℝ) * z0 + (37/4000 : ℝ) * z1 + (-37/160000 : ℝ) * z2 + (-37/3200000 : ℝ) * z3 + (-27/6500 : ℝ) * z4 ≤ (4646469/26000000 : ℝ) →
  (-3/25 : ℝ) * z0 + (-1/4000 : ℝ) * z1 + (1/160000 : ℝ) * z2 + (1/3200000 : ℝ) * z3 ≤ (-96187/800000 : ℝ) →
  (3/25 : ℝ) * z0 + (9/500 : ℝ) * z1 + (-9/10000 : ℝ) * z2 + (-9/100000 : ℝ) * z3 ≤ (8569/62500 : ℝ) →
  (-17/100 : ℝ) * z0 + (-1/50 : ℝ) * z1 + (1/1000 : ℝ) * z2 + (1/10000 : ℝ) * z3 + (27/3500 : ℝ) * z4 ≤ (-1319327/7000000 : ℝ) →
  (0 : ℝ) ≤ (-13219/403200000 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  intro z0 z1 z2 z3 z4 h0 h1 h2 h3 h4
  linear_combination (1195/576 : ℝ) * h0 + (13/7 : ℝ) * h1 + (337/1344 : ℝ) * h2 + (10/9 : ℝ) * h3 + (1 : ℝ) * h4

def claim7 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, (-3/25 : ℝ) * z0 + (-33/4000 : ℝ) * z1 + (33/160000 : ℝ) * z2 + (33/3200000 : ℝ) * z3 ≤ (-512159/4000000 : ℝ) →
  (17/100 : ℝ) * z0 + (37/4000 : ℝ) * z1 + (-37/160000 : ℝ) * z2 + (-37/3200000 : ℝ) * z3 + (-27/130000 : ℝ) * z4 ≤ (4646469/26000000 : ℝ) →
  (-3/25 : ℝ) * z0 + (-1/4000 : ℝ) * z1 + (1/160000 : ℝ) * z2 + (1/3200000 : ℝ) * z3 ≤ (-96187/800000 : ℝ) →
  (3/25 : ℝ) * z0 + (9/500 : ℝ) * z1 + (-9/10000 : ℝ) * z2 + (-9/100000 : ℝ) * z3 ≤ (8569/62500 : ℝ) →
  (-17/100 : ℝ) * z0 + (-1/50 : ℝ) * z1 + (1/1000 : ℝ) * z2 + (1/10000 : ℝ) * z3 + (27/35000 : ℝ) * z4 ≤ (-1319327/7000000 : ℝ) →
  (0 : ℝ) ≤ (-340771/576000000 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  intro z0 z1 z2 z3 z4 h0 h1 h2 h3 h4
  linear_combination (4769/1152 : ℝ) * h0 + (26/7 : ℝ) * h1 + (2195/2688 : ℝ) * h2 + (10/9 : ℝ) * h3 + (1 : ℝ) * h4

def claim8 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, (-3/25 : ℝ) * z0 + (-33/4000 : ℝ) * z1 + (33/160000 : ℝ) * z2 + (33/3200000 : ℝ) * z3 ≤ (-512159/4000000 : ℝ) →
  (17/100 : ℝ) * z0 + (37/4000 : ℝ) * z1 + (-37/160000 : ℝ) * z2 + (-37/3200000 : ℝ) * z3 + (-27/2600000 : ℝ) * z4 ≤ (4646469/26000000 : ℝ) →
  (-3/25 : ℝ) * z0 + (-1/4000 : ℝ) * z1 + (1/160000 : ℝ) * z2 + (1/3200000 : ℝ) * z3 ≤ (-96187/800000 : ℝ) →
  (3/25 : ℝ) * z0 + (9/500 : ℝ) * z1 + (-9/10000 : ℝ) * z2 + (-9/100000 : ℝ) * z3 ≤ (8569/62500 : ℝ) →
  (-17/100 : ℝ) * z0 + (-1/50 : ℝ) * z1 + (1/1000 : ℝ) * z2 + (1/10000 : ℝ) * z3 + (27/350000 : ℝ) * z4 ≤ (-1319327/7000000 : ℝ) →
  (0 : ℝ) ≤ (-6891811/4032000000 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  intro z0 z1 z2 z3 z4 h0 h1 h2 h3 h4
  linear_combination (9527/1152 : ℝ) * h0 + (52/7 : ℝ) * h1 + (5237/2688 : ℝ) * h2 + (10/9 : ℝ) * h3 + (1 : ℝ) * h4

def claim9 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, (-3/25 : ℝ) * z0 + (-33/4000 : ℝ) * z1 + (33/160000 : ℝ) * z2 + (33/3200000 : ℝ) * z3 ≤ (-512159/4000000 : ℝ) →
  (17/100 : ℝ) * z0 + (37/4000 : ℝ) * z1 + (-37/160000 : ℝ) * z2 + (-37/3200000 : ℝ) * z3 + (-27/52000000 : ℝ) * z4 ≤ (4646469/26000000 : ℝ) →
  (-3/25 : ℝ) * z0 + (-1/4000 : ℝ) * z1 + (1/160000 : ℝ) * z2 + (1/3200000 : ℝ) * z3 ≤ (-96187/800000 : ℝ) →
  (3/25 : ℝ) * z0 + (9/500 : ℝ) * z1 + (-9/10000 : ℝ) * z2 + (-9/100000 : ℝ) * z3 ≤ (8569/62500 : ℝ) →
  (-17/100 : ℝ) * z0 + (-1/50 : ℝ) * z1 + (1/1000 : ℝ) * z2 + (1/10000 : ℝ) * z3 + (27/3500000 : ℝ) * z4 ≤ (-1319327/7000000 : ℝ) →
  (0 : ℝ) ≤ (-15904639/4032000000 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  intro z0 z1 z2 z3 z4 h0 h1 h2 h3 h4
  linear_combination (19043/1152 : ℝ) * h0 + (104/7 : ℝ) * h1 + (11321/2688 : ℝ) * h2 + (10/9 : ℝ) * h3 + (1 : ℝ) * h4

def claim10 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (3/25 : ℝ) * z0 + (33/4000 : ℝ) * z1 + (-33/160000 : ℝ) * z2 + (-33/3200000 : ℝ) * z3 ≤ (512191/4000000 : ℝ) →
  (-3/25 : ℝ) * z0 + (-1/4000 : ℝ) * z1 + (1/160000 : ℝ) * z2 + (1/3200000 : ℝ) * z3 ≤ (-96187/800000 : ℝ) →
  (-3/25 : ℝ) * z0 + (-9/500 : ℝ) * z1 + (9/10000 : ℝ) * z2 + (9/100000 : ℝ) * z3 ≤ (-17137/125000 : ℝ) →
  (3/25 : ℝ) * z0 + (6/125 : ℝ) * z1 + (-3/625 : ℝ) * z2 + (-3/3125 : ℝ) * z3 ≤ (8161/50000 : ℝ) →
  (-3/25 : ℝ) * z0 + (-57/800 : ℝ) * z1 + (57/6400 : ℝ) * z2 + (57/25600 : ℝ) * z3 ≤ (-731759/4000000 : ℝ) →
  (0 : ℝ) ≤ (-679453/1536000000 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  intro z0 z1 z2 z3 z4 z5 h0 h1 h2 h3 h4
  linear_combination (26789/3072 : ℝ) * h0 + (2839/1024 : ℝ) * h1 + (95/12 : ℝ) * h2 + (95/32 : ℝ) * h3 + (1 : ℝ) * h4

def claim11 : Prop :=
  ((-512159/4000000 : ℝ) < 0) ∧
  ((-4549/14250000 : ℝ) < 0) ∧
  ((-1919833/16500000 : ℝ) < 0) ∧
  ((-2294409/16000000 : ℝ) < 0)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  ((-101731/48000000 : ℝ) < 0) ∧
  ((-30089/96000000 : ℝ) < 0) ∧
  ((-751069/760500000 : ℝ) < 0) ∧
  ((-13219/403200000 : ℝ) < 0)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  ((-340771/576000000 : ℝ) < 0) ∧
  ((-6891811/4032000000 : ℝ) < 0) ∧
  ((-15904639/4032000000 : ℝ) < 0) ∧
  ((-679453/1536000000 : ℝ) < 0)

private theorem check13 : claim13 := by
  unfold claim13
  norm_num

def claim14 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 t : ℝ, (((3 : ℝ) * z3) * (0 : ℝ)^2 + ((2 : ℝ) * z2) * (0 : ℝ)^1 + ((-2 : ℝ) * z1) = ((-2 : ℝ) * z1)) ∧
  HasDerivAt (fun x : ℝ => ((3 : ℝ) * z3) * x^2 + ((2 : ℝ) * z2) * x^1 + ((-2 : ℝ) * z1)) (((6 : ℝ) * z3) * t^1 + ((2 : ℝ) * z2)) t

private theorem check14 : claim14 := by
  unfold claim14
  intro z0 z1 z2 z3 z4 z5 z6 z7 t
  constructor
  · ring
  · have h := (((((hasDerivAt_id' t).pow 2).const_mul ((3 : ℝ) * z3)).add (((hasDerivAt_id' t).pow 1).const_mul ((2 : ℝ) * z2))).add (hasDerivAt_const t ((-2 : ℝ) * z1)))
    convert h using 1
    all_goals (norm_num [Pi.pow_apply]; try ring)

def claim15 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 t : ℝ, (((1 : ℝ) * z3) * (0 : ℝ)^3 + ((1 : ℝ) * z2) * (0 : ℝ)^2 + ((-2 : ℝ) * z1) * (0 : ℝ)^1 + (1 : ℝ) = (1 : ℝ)) ∧
  HasDerivAt (fun x : ℝ => ((1 : ℝ) * z3) * x^3 + ((1 : ℝ) * z2) * x^2 + ((-2 : ℝ) * z1) * x^1 + (1 : ℝ)) (((3 : ℝ) * z3) * t^2 + ((2 : ℝ) * z2) * t^1 + ((-2 : ℝ) * z1)) t

private theorem check15 : claim15 := by
  unfold claim15
  intro z0 z1 z2 z3 z4 z5 z6 z7 t
  constructor
  · ring
  · have h := ((((((hasDerivAt_id' t).pow 3).const_mul ((1 : ℝ) * z3)).add (((hasDerivAt_id' t).pow 2).const_mul ((1 : ℝ) * z2))).add (((hasDerivAt_id' t).pow 1).const_mul ((-2 : ℝ) * z1))).add (hasDerivAt_const t (1 : ℝ)))
    convert h using 1
    all_goals (norm_num [Pi.pow_apply]; try ring)

def claim16 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 t : ℝ, (((1 : ℝ) * z0) = ((1 : ℝ) * z0)) ∧
  HasDerivAt (fun x : ℝ => ((1 : ℝ) * z0)) ((0 : ℝ)) t

private theorem check16 : claim16 := by
  unfold claim16
  intro z0 z1 z2 z3 z4 z5 z6 z7 t
  constructor
  · ring
  · have h := (hasDerivAt_const t ((1 : ℝ) * z0))
    convert h using 1
    all_goals (norm_num [Pi.pow_apply]; try ring)

def claim17 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 z7 t : ℝ, (((1 : ℝ) * z7) * (0 : ℝ)^4 + ((1 : ℝ) * z6) * (0 : ℝ)^3 + ((1 : ℝ) * z5) * (0 : ℝ)^2 + ((1 : ℝ) * z4) * (0 : ℝ)^1 = (0 : ℝ)) ∧
  HasDerivAt (fun x : ℝ => ((1 : ℝ) * z7) * x^4 + ((1 : ℝ) * z6) * x^3 + ((1 : ℝ) * z5) * x^2 + ((1 : ℝ) * z4) * x^1) (((4 : ℝ) * z7) * t^3 + ((3 : ℝ) * z6) * t^2 + ((2 : ℝ) * z5) * t^1 + ((1 : ℝ) * z4)) t

private theorem check17 : claim17 := by
  unfold claim17
  intro z0 z1 z2 z3 z4 z5 z6 z7 t
  constructor
  · ring
  · have h := ((((((hasDerivAt_id' t).pow 4).const_mul ((1 : ℝ) * z7)).add (((hasDerivAt_id' t).pow 3).const_mul ((1 : ℝ) * z6))).add (((hasDerivAt_id' t).pow 2).const_mul ((1 : ℝ) * z5))).add (((hasDerivAt_id' t).pow 1).const_mul ((1 : ℝ) * z4)))
    convert h using 1
    all_goals (norm_num [Pi.pow_apply]; try ring)

theorem constraints : ((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ (claim7 ∧ claim8)))) ∧ (((claim9 ∧ claim10) ∧ (claim11 ∧ claim12)) ∧ ((claim13 ∧ claim14) ∧ (claim15 ∧ (claim16 ∧ claim17))))) :=
  ⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, ⟨check7, check8⟩⟩⟩⟩, ⟨⟨⟨check9, check10⟩, ⟨check11, check12⟩⟩, ⟨⟨check13, check14⟩, ⟨check15, ⟨check16, check17⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Transport.mean
#print axioms Transport.sign
#print axioms Transport.right
#print axioms Transport.left
#print axioms Transport.clock
#print axioms Transport.deceleration
#print axioms Transport.ellipse
#print axioms Transport.reversal
