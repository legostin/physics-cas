-- Polynomial identities for rational maps or a compiled obstruction.
-- Search completeness, the perturbation model and numerical probes are external.
import PhysicsCAS.Duality

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  0 < (1 : ℝ) ∧
    Duality.q1 (1 : ℝ) = (1 : ℝ) ∧
    Duality.branch 6 4 2 (1 : ℝ) (6 : ℝ) (-2 : ℝ) = 0 ∧
    (-2 : ℝ) ≤ 0 ∧
    0 < (1/32 : ℝ) ∧
    0 < (1/2 : ℝ) ∧
    (1/2 : ℝ) < (1 : ℝ) ∧
    0 < Duality.speed (1 : ℝ) (1/32 : ℝ) (1/2 : ℝ) ∧
    Duality.speed (1 : ℝ) (1/32 : ℝ) (1 : ℝ) < 0 ∧
    Duality.q2 (1 : ℝ) = (1 : ℝ) ∧
    Duality.branch 6 4 2 (1 : ℝ) (12 : ℝ) (10 : ℝ) = 0 ∧
    6 ≤ (10 : ℝ) ∧
    0 < (1/32 : ℝ) ∧
    0 < (1/2 : ℝ) ∧
    (1/2 : ℝ) < (1 : ℝ) ∧
    0 < Duality.speed (1 : ℝ) (1/32 : ℝ) (1/2 : ℝ) ∧
    Duality.speed (1 : ℝ) (1/32 : ℝ) (1 : ℝ) < 0 ∧
    Duality.slope (1 : ℝ) = (-1 : ℝ) ∧
    Duality.shift (1 : ℝ) = (1 : ℝ) ∧
    (-1 : ℝ) * (-1 : ℝ) * (1 : ℝ) = 1

private theorem check0 : claim0 := by
  unfold claim0
  norm_num [Duality.q1, Duality.q2, Duality.speed, Duality.branch, Duality.slope, Duality.shift]

def claim1 : Prop :=
  ∀ x : ℝ, ((1 : ℝ)*x^4 + (-2 : ℝ)*x^3 + (1 : ℝ)*x^2 + (-1/32 : ℝ)) * ((-1 : ℝ)) = (-1 : ℝ) * ((1 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^4 + (-2 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^3 + (1 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^2 + (-1/32 : ℝ)) ∧
    ((4 : ℝ)*x^6 + (-6 : ℝ)*x^5 + (6 : ℝ)*x^4 + (-10 : ℝ)*x^3 + (47/8 : ℝ)*x^2 + (-1/16 : ℝ)*x^1 + (-3/16 : ℝ)) = (-1 : ℝ)^2 * ((4 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^6 + (-18 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^5 + (36 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^4 + (-34 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^3 + (95/8 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^2 + (5/16 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^1 + (-3/8 : ℝ))

private theorem check1 : claim1 := by
  unfold claim1
  intro x
  constructor <;> ring

def claim2 : Prop :=
  0 < (5 : ℝ) ∧
    Duality.q1 (5 : ℝ) = (135/121 : ℝ) ∧
    Duality.branch 6 4 2 (135/121 : ℝ) (6 : ℝ) (90/11 : ℝ) = 0 ∧
    6 ≤ (90/11 : ℝ) ∧
    0 < (210419/2916000 : ℝ) ∧
    0 < (11/18 : ℝ) ∧
    (11/18 : ℝ) < (11/15 : ℝ) ∧
    0 < Duality.speed (135/121 : ℝ) (210419/2916000 : ℝ) (11/18 : ℝ) ∧
    Duality.speed (135/121 : ℝ) (210419/2916000 : ℝ) (11/15 : ℝ) < 0 ∧
    Duality.q2 (5 : ℝ) = (27/49 : ℝ) ∧
    Duality.branch 6 4 2 (27/49 : ℝ) (12 : ℝ) (-18/7 : ℝ) = 0 ∧
    (-18/7 : ℝ) ≤ 0 ∧
    0 < (539/23328 : ℝ) ∧
    0 < (7/18 : ℝ) ∧
    (7/18 : ℝ) < (7/3 : ℝ) ∧
    0 < Duality.speed (27/49 : ℝ) (539/23328 : ℝ) (7/18 : ℝ) ∧
    Duality.speed (27/49 : ℝ) (539/23328 : ℝ) (7/3 : ℝ) < 0 ∧
    Duality.slope (5 : ℝ) = (-35/11 : ℝ) ∧
    Duality.shift (5 : ℝ) = (7/3 : ℝ) ∧
    (-11/175 : ℝ) * (-35/11 : ℝ) * (5 : ℝ) = 1

private theorem check2 : claim2 := by
  unfold claim2
  norm_num [Duality.q1, Duality.q2, Duality.speed, Duality.branch, Duality.slope, Duality.shift]

def claim3 : Prop :=
  ∀ x : ℝ, ((135/121 : ℝ)*x^4 + (-2 : ℝ)*x^3 + (1 : ℝ)*x^2 + (-210419/2916000 : ℝ)) * ((-35/11 : ℝ)) = (-11/175 : ℝ) * ((27/49 : ℝ)*((-35/11 : ℝ)*x^1 + (7/3 : ℝ))^4 + (-2 : ℝ)*((-35/11 : ℝ)*x^1 + (7/3 : ℝ))^3 + (1 : ℝ)*((-35/11 : ℝ)*x^1 + (7/3 : ℝ))^2 + (-539/23328 : ℝ)) ∧
    ((72900/14641 : ℝ)*x^6 + (-24030/1331 : ℝ)*x^5 + (3330/121 : ℝ)*x^4 + (-222/11 : ℝ)*x^3 + (30661/5400 : ℝ)*x^2 + (19129/32400 : ℝ)*x^1 + (-210419/486000 : ℝ)) = (-11/175 : ℝ)^2 * ((2916/2401 : ℝ)*((-35/11 : ℝ)*x^1 + (7/3 : ℝ))^6 + (-1026/343 : ℝ)*((-35/11 : ℝ)*x^1 + (7/3 : ℝ))^5 + (180/49 : ℝ)*((-35/11 : ℝ)*x^1 + (7/3 : ℝ))^4 + (-150/7 : ℝ)*((-35/11 : ℝ)*x^1 + (7/3 : ℝ))^3 + (2581/216 : ℝ)*((-35/11 : ℝ)*x^1 + (7/3 : ℝ))^2 + (-77/1296 : ℝ)*((-35/11 : ℝ)*x^1 + (7/3 : ℝ))^1 + (-539/1944 : ℝ))

private theorem check3 : claim3 := by
  unfold claim3
  intro x
  constructor <;> ring

def claim4 : Prop :=
  0 < (1/5 : ℝ) ∧
    Duality.q1 (1/5 : ℝ) = (27/49 : ℝ) ∧
    Duality.branch 6 4 2 (27/49 : ℝ) (12 : ℝ) (-18/7 : ℝ) = 0 ∧
    (-18/7 : ℝ) ≤ 0 ∧
    0 < (539/23328 : ℝ) ∧
    0 < (7/18 : ℝ) ∧
    (7/18 : ℝ) < (7/3 : ℝ) ∧
    0 < Duality.speed (27/49 : ℝ) (539/23328 : ℝ) (7/18 : ℝ) ∧
    Duality.speed (27/49 : ℝ) (539/23328 : ℝ) (7/3 : ℝ) < 0 ∧
    Duality.q2 (1/5 : ℝ) = (135/121 : ℝ) ∧
    Duality.branch 6 4 2 (135/121 : ℝ) (6 : ℝ) (90/11 : ℝ) = 0 ∧
    6 ≤ (90/11 : ℝ) ∧
    0 < (210419/2916000 : ℝ) ∧
    0 < (11/18 : ℝ) ∧
    (11/18 : ℝ) < (11/15 : ℝ) ∧
    0 < Duality.speed (135/121 : ℝ) (210419/2916000 : ℝ) (11/18 : ℝ) ∧
    Duality.speed (135/121 : ℝ) (210419/2916000 : ℝ) (11/15 : ℝ) < 0 ∧
    Duality.slope (1/5 : ℝ) = (-11/35 : ℝ) ∧
    Duality.shift (1/5 : ℝ) = (11/15 : ℝ) ∧
    (-175/11 : ℝ) * (-11/35 : ℝ) * (1/5 : ℝ) = 1

private theorem check4 : claim4 := by
  unfold claim4
  norm_num [Duality.q1, Duality.q2, Duality.speed, Duality.branch, Duality.slope, Duality.shift]

def claim5 : Prop :=
  ∀ x : ℝ, ((27/49 : ℝ)*x^4 + (-2 : ℝ)*x^3 + (1 : ℝ)*x^2 + (-539/23328 : ℝ)) * ((-11/35 : ℝ)) = (-175/11 : ℝ) * ((135/121 : ℝ)*((-11/35 : ℝ)*x^1 + (11/15 : ℝ))^4 + (-2 : ℝ)*((-11/35 : ℝ)*x^1 + (11/15 : ℝ))^3 + (1 : ℝ)*((-11/35 : ℝ)*x^1 + (11/15 : ℝ))^2 + (-210419/2916000 : ℝ)) ∧
    ((2916/2401 : ℝ)*x^6 + (-1026/343 : ℝ)*x^5 + (180/49 : ℝ)*x^4 + (-150/7 : ℝ)*x^3 + (2581/216 : ℝ)*x^2 + (-77/1296 : ℝ)*x^1 + (-539/1944 : ℝ)) = (-175/11 : ℝ)^2 * ((72900/14641 : ℝ)*((-11/35 : ℝ)*x^1 + (11/15 : ℝ))^6 + (-24030/1331 : ℝ)*((-11/35 : ℝ)*x^1 + (11/15 : ℝ))^5 + (3330/121 : ℝ)*((-11/35 : ℝ)*x^1 + (11/15 : ℝ))^4 + (-222/11 : ℝ)*((-11/35 : ℝ)*x^1 + (11/15 : ℝ))^3 + (30661/5400 : ℝ)*((-11/35 : ℝ)*x^1 + (11/15 : ℝ))^2 + (19129/32400 : ℝ)*((-11/35 : ℝ)*x^1 + (11/15 : ℝ))^1 + (-210419/486000 : ℝ))

private theorem check5 : claim5 := by
  unfold claim5
  intro x
  constructor <;> ring

def claim6 : Prop :=
  0 < (1 : ℝ) ∧
    Duality.q1 (1 : ℝ) = (1 : ℝ) ∧
    Duality.branch 6 4 2 (1 : ℝ) (12 : ℝ) (10 : ℝ) = 0 ∧
    6 ≤ (10 : ℝ) ∧
    0 < (1/32 : ℝ) ∧
    0 < (1/2 : ℝ) ∧
    (1/2 : ℝ) < (1 : ℝ) ∧
    0 < Duality.speed (1 : ℝ) (1/32 : ℝ) (1/2 : ℝ) ∧
    Duality.speed (1 : ℝ) (1/32 : ℝ) (1 : ℝ) < 0 ∧
    Duality.q2 (1 : ℝ) = (1 : ℝ) ∧
    Duality.branch 6 4 2 (1 : ℝ) (6 : ℝ) (-2 : ℝ) = 0 ∧
    (-2 : ℝ) ≤ 0 ∧
    0 < (1/32 : ℝ) ∧
    0 < (1/2 : ℝ) ∧
    (1/2 : ℝ) < (1 : ℝ) ∧
    0 < Duality.speed (1 : ℝ) (1/32 : ℝ) (1/2 : ℝ) ∧
    Duality.speed (1 : ℝ) (1/32 : ℝ) (1 : ℝ) < 0 ∧
    Duality.slope (1 : ℝ) = (-1 : ℝ) ∧
    Duality.shift (1 : ℝ) = (1 : ℝ) ∧
    (-1 : ℝ) * (-1 : ℝ) * (1 : ℝ) = 1

private theorem check6 : claim6 := by
  unfold claim6
  norm_num [Duality.q1, Duality.q2, Duality.speed, Duality.branch, Duality.slope, Duality.shift]

def claim7 : Prop :=
  ∀ x : ℝ, ((1 : ℝ)*x^4 + (-2 : ℝ)*x^3 + (1 : ℝ)*x^2 + (-1/32 : ℝ)) * ((-1 : ℝ)) = (-1 : ℝ) * ((1 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^4 + (-2 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^3 + (1 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^2 + (-1/32 : ℝ)) ∧
    ((4 : ℝ)*x^6 + (-18 : ℝ)*x^5 + (36 : ℝ)*x^4 + (-34 : ℝ)*x^3 + (95/8 : ℝ)*x^2 + (5/16 : ℝ)*x^1 + (-3/8 : ℝ)) = (-1 : ℝ)^2 * ((4 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^6 + (-6 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^5 + (6 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^4 + (-10 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^3 + (47/8 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^2 + (-1/16 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^1 + (-3/16 : ℝ))

private theorem check7 : claim7 := by
  unfold claim7
  intro x
  constructor <;> ring

def claim8 : Prop :=
  0 < (1 : ℝ) ∧
    Duality.q1 (1 : ℝ) = (1 : ℝ) ∧
    Duality.branch 6 4 2 (1 : ℝ) (6 : ℝ) (8 : ℝ) = 0 ∧
    6 ≤ (8 : ℝ) ∧
    0 < (1/32 : ℝ) ∧
    0 < (1/2 : ℝ) ∧
    (1/2 : ℝ) < (1 : ℝ) ∧
    0 < Duality.speed (1 : ℝ) (1/32 : ℝ) (1/2 : ℝ) ∧
    Duality.speed (1 : ℝ) (1/32 : ℝ) (1 : ℝ) < 0 ∧
    Duality.q2 (1 : ℝ) = (1 : ℝ) ∧
    Duality.branch 6 4 2 (1 : ℝ) (2 : ℝ) (0 : ℝ) = 0 ∧
    (0 : ℝ) ≤ 0 ∧
    0 < (1/32 : ℝ) ∧
    0 < (1/2 : ℝ) ∧
    (1/2 : ℝ) < (1 : ℝ) ∧
    0 < Duality.speed (1 : ℝ) (1/32 : ℝ) (1/2 : ℝ) ∧
    Duality.speed (1 : ℝ) (1/32 : ℝ) (1 : ℝ) < 0 ∧
    Duality.slope (1 : ℝ) = (-1 : ℝ) ∧
    Duality.shift (1 : ℝ) = (1 : ℝ) ∧
    (-1 : ℝ) * (-1 : ℝ) * (1 : ℝ) = 1

private theorem check8 : claim8 := by
  unfold claim8
  norm_num [Duality.q1, Duality.q2, Duality.speed, Duality.branch, Duality.slope, Duality.shift]

def claim9 : Prop :=
  ∀ x : ℝ, ((1 : ℝ)*x^4 + (-2 : ℝ)*x^3 + (1 : ℝ)*x^2 + (-1/32 : ℝ)) * ((-1 : ℝ)) = (-1 : ℝ) * ((1 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^4 + (-2 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^3 + (1 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^2 + (-1/32 : ℝ)) ∧
    ((4 : ℝ)*x^6 + (-16 : ℝ)*x^5 + (26 : ℝ)*x^4 + (-20 : ℝ)*x^3 + (47/8 : ℝ)*x^2 + (1/4 : ℝ)*x^1 + (-3/16 : ℝ)) = (-1 : ℝ)^2 * ((4 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^6 + (-8 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^5 + (6 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^4 + (-4 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^3 + (15/8 : ℝ)*((-1 : ℝ)*x^1 + (1 : ℝ))^2 + (-1/16 : ℝ))

private theorem check9 : claim9 := by
  unfold claim9
  intro x
  constructor <;> ring

def claim10 : Prop :=
  0 < (4 : ℝ) ∧
    Duality.q1 (4 : ℝ) = (10/9 : ℝ) ∧
    Duality.branch 6 4 2 (10/9 : ℝ) (42 : ℝ) (-32/3 : ℝ) = 0 ∧
    (-32/3 : ℝ) ≤ 0 ∧
    0 < (2277/32000 : ℝ) ∧
    0 < (3/5 : ℝ) ∧
    (3/5 : ℝ) < (3/4 : ℝ) ∧
    0 < Duality.speed (10/9 : ℝ) (2277/32000 : ℝ) (3/5 : ℝ) ∧
    Duality.speed (10/9 : ℝ) (2277/32000 : ℝ) (3/4 : ℝ) < 0 ∧
    Duality.q2 (4 : ℝ) = (5/8 : ℝ) ∧
    Duality.branch 6 4 2 (5/8 : ℝ) (210 : ℝ) (26 : ℝ) = 0 ∧
    6 ≤ (26 : ℝ) ∧
    0 < (3/125 : ℝ) ∧
    0 < (2/5 : ℝ) ∧
    (2/5 : ℝ) < (2 : ℝ) ∧
    0 < Duality.speed (5/8 : ℝ) (3/125 : ℝ) (2/5 : ℝ) ∧
    Duality.speed (5/8 : ℝ) (3/125 : ℝ) (2 : ℝ) < 0 ∧
    Duality.slope (4 : ℝ) = (-8/3 : ℝ) ∧
    Duality.shift (4 : ℝ) = (2 : ℝ) ∧
    (-3/32 : ℝ) * (-8/3 : ℝ) * (4 : ℝ) = 1

private theorem check10 : claim10 := by
  unfold claim10
  norm_num [Duality.q1, Duality.q2, Duality.speed, Duality.branch, Duality.slope, Duality.shift]

def claim11 : Prop :=
  ∀ x : ℝ, ((10/9 : ℝ)*x^4 + (-2 : ℝ)*x^3 + (1 : ℝ)*x^2 + (-2277/32000 : ℝ)) * ((-8/3 : ℝ)) = (-3/32 : ℝ) * ((5/8 : ℝ)*((-8/3 : ℝ)*x^1 + (2 : ℝ))^4 + (-2 : ℝ)*((-8/3 : ℝ)*x^1 + (2 : ℝ))^3 + (1 : ℝ)*((-8/3 : ℝ)*x^1 + (2 : ℝ))^2 + (-3/125 : ℝ)) ∧
    ((400/81 : ℝ)*x^6 + (80/27 : ℝ)*x^5 + (268/9 : ℝ)*x^4 + (-220/3 : ℝ)*x^3 + (33347/800 : ℝ)*x^2 + (-759/1000 : ℝ)*x^1 + (-47817/16000 : ℝ)) = (-3/32 : ℝ)^2 * ((25/16 : ℝ)*((-8/3 : ℝ)*x^1 + (2 : ℝ))^6 + (-85/4 : ℝ)*((-8/3 : ℝ)*x^1 + (2 : ℝ))^5 + (743/4 : ℝ)*((-8/3 : ℝ)*x^1 + (2 : ℝ))^4 + (-446 : ℝ)*((-8/3 : ℝ)*x^1 + (2 : ℝ))^3 + (10497/50 : ℝ)*((-8/3 : ℝ)*x^1 + (2 : ℝ))^2 + (78/125 : ℝ)*((-8/3 : ℝ)*x^1 + (2 : ℝ))^1 + (-126/25 : ℝ))

private theorem check11 : claim11 := by
  unfold claim11
  intro x
  constructor <;> ring

def claim12 : Prop :=
  0 < (13/2 : ℝ) ∧
    Duality.q1 (13/2 : ℝ) = (1755/1568 : ℝ) ∧
    Duality.branch 6 4 2 (1755/1568 : ℝ) (42 : ℝ) (117/7 : ℝ) = 0 ∧
    6 ≤ (117/7 : ℝ) ∧
    0 < (14596904/200201625 : ℝ) ∧
    0 < (28/45 : ℝ) ∧
    (28/45 : ℝ) < (28/39 : ℝ) ∧
    0 < Duality.speed (1755/1568 : ℝ) (14596904/200201625 : ℝ) (28/45 : ℝ) ∧
    Duality.speed (1755/1568 : ℝ) (14596904/200201625 : ℝ) (28/39 : ℝ) < 0 ∧
    Duality.q2 (13/2 : ℝ) = (135/289 : ℝ) ∧
    Duality.branch 6 4 2 (135/289 : ℝ) (210 : ℝ) (-288/17 : ℝ) = 0 ∧
    (-288/17 : ℝ) ≤ 0 ∧
    0 < (2023/91125 : ℝ) ∧
    0 < (17/45 : ℝ) ∧
    (17/45 : ℝ) < (17/6 : ℝ) ∧
    0 < Duality.speed (135/289 : ℝ) (2023/91125 : ℝ) (17/45 : ℝ) ∧
    Duality.speed (135/289 : ℝ) (2023/91125 : ℝ) (17/6 : ℝ) < 0 ∧
    Duality.slope (13/2 : ℝ) = (-221/56 : ℝ) ∧
    Duality.shift (13/2 : ℝ) = (17/6 : ℝ) ∧
    (-112/2873 : ℝ) * (-221/56 : ℝ) * (13/2 : ℝ) = 1

private theorem check12 : claim12 := by
  unfold claim12
  norm_num [Duality.q1, Duality.q2, Duality.speed, Duality.branch, Duality.slope, Duality.shift]

def claim13 : Prop :=
  ∀ x : ℝ, ((1755/1568 : ℝ)*x^4 + (-2 : ℝ)*x^3 + (1 : ℝ)*x^2 + (-14596904/200201625 : ℝ)) * ((-221/56 : ℝ)) = (-112/2873 : ℝ) * ((135/289 : ℝ)*((-221/56 : ℝ)*x^1 + (17/6 : ℝ))^4 + (-2 : ℝ)*((-221/56 : ℝ)*x^1 + (17/6 : ℝ))^3 + (1 : ℝ)*((-221/56 : ℝ)*x^1 + (17/6 : ℝ))^2 + (-2023/91125 : ℝ)) ∧
    ((3080025/614656 : ℝ)*x^6 + (-303615/10976 : ℝ)*x^5 + (66573/784 : ℝ)*x^4 + (-705/7 : ℝ)*x^3 + (4753913/114075 : ℝ)*x^2 + (2085272/1711125 : ℝ)*x^1 + (-204356656/66733875 : ℝ)) = (-112/2873 : ℝ)^2 * ((72900/83521 : ℝ)*((-221/56 : ℝ)*x^1 + (17/6 : ℝ))^6 + (20520/4913 : ℝ)*((-221/56 : ℝ)*x^1 + (17/6 : ℝ))^5 + (19098/289 : ℝ)*((-221/56 : ℝ)*x^1 + (17/6 : ℝ))^4 + (-6852/17 : ℝ)*((-221/56 : ℝ)*x^1 + (17/6 : ℝ))^3 + (141722/675 : ℝ)*((-221/56 : ℝ)*x^1 + (17/6 : ℝ))^2 + (-3808/10125 : ℝ)*((-221/56 : ℝ)*x^1 + (17/6 : ℝ))^1 + (-28322/6075 : ℝ))

private theorem check13 : claim13 := by
  unfold claim13
  intro x
  constructor <;> ring

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 ∧ claim4 ∧ claim5 ∧ claim6 ∧ claim7 ∧ claim8 ∧ claim9 ∧ claim10 ∧ claim11 ∧ claim12 ∧ claim13 :=
  ⟨check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13⟩

end Generated
#print axioms Generated.constraints
#print axioms Duality.pullback
#print axioms Duality.amplitude
#print axioms Duality.geometry
#print axioms Duality.transport
#print axioms Duality.exterior
#print axioms Duality.angular
#print axioms Duality.cross
#print axioms Duality.selected
#print axioms Duality.ladder
#print axioms Duality.recover
#print axioms Duality.five
#print axioms Duality.identify
