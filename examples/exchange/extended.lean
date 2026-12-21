-- Exact claims about the compiled inequalities over real coefficients.
-- Physical assumptions, the data and construction of the matrix are external.
import PhysicsCAS

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def domain0 (z0 z1 z2 : ℝ) : Prop :=
    (178/25 : ℝ) * z0 + (773/500 : ℝ) * z1 ≤ (330 : ℝ) ∧
    (-178/25 : ℝ) * z0 + (-773/500 : ℝ) * z1 ≤ (390 : ℝ) ∧
    (33/10 : ℝ) * z0 + (19/10 : ℝ) * z1 ≤ (91/10 : ℝ) ∧
    (-33/10 : ℝ) * z0 + (-19/10 : ℝ) * z1 ≤ (61/10 : ℝ)

def claim0 : Prop :=
  ∃ z0 z1 z2 : ℝ, domain0 z0 z1 z2

private theorem check0 : claim0 := by
  unfold claim0
  refine ⟨(3182153/42131 : ℝ), (-5662160/42131 : ℝ), (0 : ℝ), ?_⟩
  norm_num [domain0]

def domain2 (z0 z1 z2 : ℝ) : Prop :=
    (513/100 : ℝ) * z0 + (493/500 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (210 : ℝ) ∧
    (-513/100 : ℝ) * z0 + (-493/500 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (210 : ℝ) ∧
    (1 : ℝ) * z1 ≤ (8000 : ℝ) ∧
    (-1 : ℝ) * z1 ≤ (36000 : ℝ) ∧
    (1 : ℝ) * z0 ≤ (6700000 : ℝ) ∧
    (-1 : ℝ) * z0 ≤ (2500000 : ℝ)

def claim1 : Prop :=
  ∃ z0 z1 z2 : ℝ, domain2 z0 z1 z2

private theorem check1 : claim1 := by
  unfold claim1
  refine ⟨(-2500000 : ℝ), (-36000 : ℝ), (-12860706 : ℝ), ?_⟩
  norm_num [domain2]

def claim2 : Prop :=
  ∀ a b z0 z1 z2 : ℝ, (950 : ℝ) * (a * ((-178/25 : ℝ) * z0 + (-773/500 : ℝ) * z1)) * (b * ((-1 : ℝ) * z1)) + (1650 : ℝ) * (a * ((-178/25 : ℝ) * z0 + (-773/500 : ℝ) * z1)) * (b * ((-1 : ℝ) * z0)) + (-773 : ℝ) * (a * ((-33/10 : ℝ) * z0 + (-19/10 : ℝ) * z1)) * (b * ((-1 : ℝ) * z1)) + (-3560 : ℝ) * (a * ((-33/10 : ℝ) * z0 + (-19/10 : ℝ) * z1)) * (b * ((-1 : ℝ) * z0)) = 0

private theorem check2 : claim2 := by
  unfold claim2
  intro a b z0 z1 z2
  ring

def claim3 : Prop :=
  ∃ a0 a1 z0 z1 z2 : ℝ,
    (-330 : ℝ) ≤ a0 * ((-178/25 : ℝ) * z0 + (-773/500 : ℝ) * z1) ∧
    a0 * ((-178/25 : ℝ) * z0 + (-773/500 : ℝ) * z1) ≤ (390 : ℝ) ∧
    (-91/10 : ℝ) ≤ a0 * ((-33/10 : ℝ) * z0 + (-19/10 : ℝ) * z1) ∧
    a0 * ((-33/10 : ℝ) * z0 + (-19/10 : ℝ) * z1) ≤ (61/10 : ℝ) ∧
    (-210 : ℝ) ≤ a1 * ((-513/100 : ℝ) * z0 + (-493/500 : ℝ) * z1 + (1 : ℝ) * z2) ∧
    a1 * ((-513/100 : ℝ) * z0 + (-493/500 : ℝ) * z1 + (1 : ℝ) * z2) ≤ (210 : ℝ) ∧
    (-8000 : ℝ) ≤ a1 * ((-1 : ℝ) * z1) ∧
    a1 * ((-1 : ℝ) * z1) ≤ (36000 : ℝ) ∧
    (-6700000 : ℝ) ≤ a1 * ((-1 : ℝ) * z0) ∧
    a1 * ((-1 : ℝ) * z0) ≤ (2500000 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  refine ⟨(0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ?_⟩
  norm_num

def domain6 (z0 z1 z2 z3 z4 : ℝ) : Prop :=
    (-1 : ℝ) * z3 ≤ (-1 : ℝ) ∧
    (1 : ℝ) * z3 ≤ (1 : ℝ) ∧
    (178/25 : ℝ) * z0 + (773/500 : ℝ) * z1 + (-330 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (-178/25 : ℝ) * z0 + (-773/500 : ℝ) * z1 + (-390 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (33/10 : ℝ) * z0 + (19/10 : ℝ) * z1 + (-91/10 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (-33/10 : ℝ) * z0 + (-19/10 : ℝ) * z1 + (-61/10 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (513/100 : ℝ) * z0 + (493/500 : ℝ) * z1 + (-1 : ℝ) * z2 + (-210 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (-513/100 : ℝ) * z0 + (-493/500 : ℝ) * z1 + (1 : ℝ) * z2 + (-210 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z1 + (-8000 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z1 + (-36000 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z0 + (-6700000 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z0 + (-2500000 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (0 : ℝ) ≤ (0 : ℝ) ∧
    (0 : ℝ) ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z3 + (3/4 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z3 + (-5/4 : ℝ) * z4 ≤ (0 : ℝ)

def claim4 : Prop :=
  ∃ z0 z1 z2 z3 z4 : ℝ, domain6 z0 z1 z2 z3 z4

private theorem check4 : claim4 := by
  unfold claim4
  refine ⟨(3182153/42131 : ℝ), (-5662160/42131 : ℝ), (366354713/4213100 : ℝ), (1 : ℝ), (4/5 : ℝ), ?_⟩
  norm_num [domain6]

def domain8 (z0 z1 z2 : ℝ) : Prop :=
    (178/25 : ℝ) * z0 + (773/500 : ℝ) * z1 ≤ (330 : ℝ) ∧
    (-178/25 : ℝ) * z0 + (-773/500 : ℝ) * z1 ≤ (390 : ℝ) ∧
    (33/10 : ℝ) * z0 + (19/10 : ℝ) * z1 ≤ (91/10 : ℝ) ∧
    (-33/10 : ℝ) * z0 + (-19/10 : ℝ) * z1 ≤ (61/10 : ℝ)

def claim5 : Prop :=
  (∀ z0 z1 z2 : ℝ, domain8 z0 z1 z2 → (1 : ℝ) * z1 ≤ (6758960/42131 : ℝ)) ∧
  (∃ z0 z1 z2 : ℝ, domain8 z0 z1 z2 ∧ (1 : ℝ) * z1 = (6758960/42131 : ℝ))

private theorem check5 : claim5 := by
  unfold claim5
  constructor
  · intro z0 z1 z2 h
    rcases h with ⟨h0, h1, h2, h3⟩
    linear_combination (16500/42131 : ℝ) * h1 + (35600/42131 : ℝ) * h2
  · refine ⟨(-3775343/42131 : ℝ), (6758960/42131 : ℝ), (0 : ℝ), ?_⟩
    norm_num [domain8]

def claim6 : Prop :=
  (∀ z0 z1 z2 : ℝ, domain8 z0 z1 z2 → (-1 : ℝ) * z1 ≤ (5662160/42131 : ℝ)) ∧
  (∃ z0 z1 z2 : ℝ, domain8 z0 z1 z2 ∧ (-1 : ℝ) * z1 = (5662160/42131 : ℝ))

private theorem check6 : claim6 := by
  unfold claim6
  constructor
  · intro z0 z1 z2 h
    rcases h with ⟨h0, h1, h2, h3⟩
    linear_combination (16500/42131 : ℝ) * h0 + (35600/42131 : ℝ) * h3
  · refine ⟨(3182153/42131 : ℝ), (-5662160/42131 : ℝ), (0 : ℝ), ?_⟩
    norm_num [domain8]

def domain11 (z0 z1 z2 z3 z4 : ℝ) : Prop :=
    (-1 : ℝ) * z3 ≤ (-1 : ℝ) ∧
    (1 : ℝ) * z3 ≤ (1 : ℝ) ∧
    (178/25 : ℝ) * z0 + (773/500 : ℝ) * z1 + (-330 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (-178/25 : ℝ) * z0 + (-773/500 : ℝ) * z1 + (-390 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (33/10 : ℝ) * z0 + (19/10 : ℝ) * z1 + (-91/10 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (-33/10 : ℝ) * z0 + (-19/10 : ℝ) * z1 + (-61/10 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (513/100 : ℝ) * z0 + (493/500 : ℝ) * z1 + (-1 : ℝ) * z2 + (-210 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (-513/100 : ℝ) * z0 + (-493/500 : ℝ) * z1 + (1 : ℝ) * z2 + (-210 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (0 : ℝ) ≤ (0 : ℝ) ∧
    (0 : ℝ) ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z3 + (3/4 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z3 + (-5/4 : ℝ) * z4 ≤ (0 : ℝ)

def claim7 : Prop :=
  (∀ z0 z1 z2 z3 z4 : ℝ, domain11 z0 z1 z2 z3 z4 → (1 : ℝ) * z1 ≤ (6758960/42131 : ℝ)) ∧
  (∃ z0 z1 z2 z3 z4 : ℝ, domain11 z0 z1 z2 z3 z4 ∧ (1 : ℝ) * z1 = (6758960/42131 : ℝ))

private theorem check7 : claim7 := by
  unfold claim7
  constructor
  · intro z0 z1 z2 z3 z4 h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    linear_combination (6758960/42131 : ℝ) * h1 + (16500/42131 : ℝ) * h3 + (35600/42131 : ℝ) * h4
  · refine ⟨(-3775343/42131 : ℝ), (6758960/42131 : ℝ), (-1978118303/4213100 : ℝ), (1 : ℝ), (4/5 : ℝ), ?_⟩
    norm_num [domain11]

def claim8 : Prop :=
  (∀ z0 z1 z2 z3 z4 : ℝ, domain11 z0 z1 z2 z3 z4 → (-1 : ℝ) * z1 ≤ (5662160/42131 : ℝ)) ∧
  (∃ z0 z1 z2 z3 z4 : ℝ, domain11 z0 z1 z2 z3 z4 ∧ (-1 : ℝ) * z1 = (5662160/42131 : ℝ))

private theorem check8 : claim8 := by
  unfold claim8
  constructor
  · intro z0 z1 z2 z3 z4 h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    linear_combination (5662160/42131 : ℝ) * h1 + (16500/42131 : ℝ) * h2 + (35600/42131 : ℝ) * h5
  · refine ⟨(3182153/42131 : ℝ), (-5662160/42131 : ℝ), (366354713/4213100 : ℝ), (1 : ℝ), (4/5 : ℝ), ?_⟩
    norm_num [domain11]

def domain14 (z0 z1 z2 : ℝ) : Prop :=
    (513/100 : ℝ) * z0 + (493/500 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (210 : ℝ) ∧
    (-513/100 : ℝ) * z0 + (-493/500 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (210 : ℝ)

def claim9 : Prop :=
  ∀ t : ℝ, ∃ z0 z1 z2 : ℝ, domain14 z0 z1 z2 ∧ (-1 : ℝ) * z1 = t

private theorem check9 : claim9 := by
  unfold claim9
  intro t
  refine ⟨(-7000/171 : ℝ) + (t - (0 : ℝ)) * (493/2565 : ℝ), (0 : ℝ) + (t - (0 : ℝ)) * (-1 : ℝ), (0 : ℝ) + (t - (0 : ℝ)) * (0 : ℝ), ?_⟩
  unfold domain14
  ring_nf
  norm_num

def domain16 (z0 z1 z2 z3 z4 : ℝ) : Prop :=
    (-1 : ℝ) * z4 ≤ (-1 : ℝ) ∧
    (1 : ℝ) * z4 ≤ (1 : ℝ) ∧
    (178/25 : ℝ) * z0 + (773/500 : ℝ) * z1 + (-330 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (-178/25 : ℝ) * z0 + (-773/500 : ℝ) * z1 + (-390 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (33/10 : ℝ) * z0 + (19/10 : ℝ) * z1 + (-91/10 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (-33/10 : ℝ) * z0 + (-19/10 : ℝ) * z1 + (-61/10 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (513/100 : ℝ) * z0 + (493/500 : ℝ) * z1 + (-1 : ℝ) * z2 + (-210 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (-513/100 : ℝ) * z0 + (-493/500 : ℝ) * z1 + (1 : ℝ) * z2 + (-210 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (0 : ℝ) ≤ (0 : ℝ) ∧
    (0 : ℝ) ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z3 + (3/4 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z3 + (-5/4 : ℝ) * z4 ≤ (0 : ℝ)

def claim10 : Prop :=
  (∀ z0 z1 z2 z3 z4 : ℝ, domain16 z0 z1 z2 z3 z4 → (1 : ℝ) * z1 ≤ (8448700/42131 : ℝ)) ∧
  (∃ z0 z1 z2 z3 z4 : ℝ, domain16 z0 z1 z2 z3 z4 ∧ (1 : ℝ) * z1 = (8448700/42131 : ℝ))

private theorem check10 : claim10 := by
  unfold claim10
  constructor
  · intro z0 z1 z2 z3 z4 h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    linear_combination (8448700/42131 : ℝ) * h1 + (16500/42131 : ℝ) * h3 + (35600/42131 : ℝ) * h4 + (6758960/42131 : ℝ) * h11
  · refine ⟨(-18876715/168524 : ℝ), (8448700/42131 : ℝ), (-1978118303/3370480 : ℝ), (5/4 : ℝ), (1 : ℝ), ?_⟩
    norm_num [domain16]

def claim11 : Prop :=
  (∀ z0 z1 z2 z3 z4 : ℝ, domain16 z0 z1 z2 z3 z4 → (-1 : ℝ) * z1 ≤ (7077700/42131 : ℝ)) ∧
  (∃ z0 z1 z2 z3 z4 : ℝ, domain16 z0 z1 z2 z3 z4 ∧ (-1 : ℝ) * z1 = (7077700/42131 : ℝ))

private theorem check11 : claim11 := by
  unfold claim11
  constructor
  · intro z0 z1 z2 z3 z4 h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    linear_combination (7077700/42131 : ℝ) * h1 + (16500/42131 : ℝ) * h2 + (35600/42131 : ℝ) * h5 + (5662160/42131 : ℝ) * h11
  · refine ⟨(15910765/168524 : ℝ), (-7077700/42131 : ℝ), (366354713/3370480 : ℝ), (5/4 : ℝ), (1 : ℝ), ?_⟩
    norm_num [domain16]

def domain19 (z0 z1 z2 : ℝ) : Prop :=
    (513/100 : ℝ) * z0 + (493/500 : ℝ) * z1 + (-1 : ℝ) * z2 ≤ (210 : ℝ) ∧
    (-513/100 : ℝ) * z0 + (-493/500 : ℝ) * z1 + (1 : ℝ) * z2 ≤ (210 : ℝ) ∧
    (1 : ℝ) * z1 ≤ (8000 : ℝ) ∧
    (-1 : ℝ) * z1 ≤ (36000 : ℝ)

def claim12 : Prop :=
  ∀ t : ℝ, ∃ z0 z1 z2 : ℝ, domain19 z0 z1 z2 ∧ (-1 : ℝ) * z0 = t

private theorem check12 : claim12 := by
  unfold claim12
  intro t
  refine ⟨(1176200/171 : ℝ) + (t - (-1176200/171 : ℝ)) * (-1 : ℝ), (-36000 : ℝ) + (t - (-1176200/171 : ℝ)) * (0 : ℝ), (0 : ℝ) + (t - (-1176200/171 : ℝ)) * (-513/100 : ℝ), ?_⟩
  unfold domain19
  ring_nf
  norm_num

def domain21 (z0 z1 z2 z3 z4 : ℝ) : Prop :=
    (-1 : ℝ) * z4 ≤ (-1 : ℝ) ∧
    (1 : ℝ) * z4 ≤ (1 : ℝ) ∧
    (178/25 : ℝ) * z0 + (773/500 : ℝ) * z1 + (-330 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (-178/25 : ℝ) * z0 + (-773/500 : ℝ) * z1 + (-390 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (33/10 : ℝ) * z0 + (19/10 : ℝ) * z1 + (-91/10 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (-33/10 : ℝ) * z0 + (-19/10 : ℝ) * z1 + (-61/10 : ℝ) * z3 ≤ (0 : ℝ) ∧
    (513/100 : ℝ) * z0 + (493/500 : ℝ) * z1 + (-1 : ℝ) * z2 + (-210 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (-513/100 : ℝ) * z0 + (-493/500 : ℝ) * z1 + (1 : ℝ) * z2 + (-210 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z1 + (-8000 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z1 + (-36000 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (0 : ℝ) ≤ (0 : ℝ) ∧
    (0 : ℝ) ≤ (0 : ℝ) ∧
    (-1 : ℝ) * z3 + (3/4 : ℝ) * z4 ≤ (0 : ℝ) ∧
    (1 : ℝ) * z3 + (-5/4 : ℝ) * z4 ≤ (0 : ℝ)

def claim13 : Prop :=
  (∀ z0 z1 z2 z3 z4 : ℝ, domain21 z0 z1 z2 z3 z4 → (1 : ℝ) * z0 ≤ (15910765/168524 : ℝ)) ∧
  (∃ z0 z1 z2 z3 z4 : ℝ, domain21 z0 z1 z2 z3 z4 ∧ (1 : ℝ) * z0 = (15910765/168524 : ℝ))

private theorem check13 : claim13 := by
  unfold claim13
  constructor
  · intro z0 z1 z2 z3 z4 h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    linear_combination (15910765/168524 : ℝ) * h1 + (9500/42131 : ℝ) * h2 + (7730/42131 : ℝ) * h5 + (3182153/42131 : ℝ) * h13
  · refine ⟨(15910765/168524 : ℝ), (-7077700/42131 : ℝ), (366354713/3370480 : ℝ), (5/4 : ℝ), (1 : ℝ), ?_⟩
    norm_num [domain21]

def claim14 : Prop :=
  (∀ z0 z1 z2 z3 z4 : ℝ, domain21 z0 z1 z2 z3 z4 → (-1 : ℝ) * z0 ≤ (18876715/168524 : ℝ)) ∧
  (∃ z0 z1 z2 z3 z4 : ℝ, domain21 z0 z1 z2 z3 z4 ∧ (-1 : ℝ) * z0 = (18876715/168524 : ℝ))

private theorem check14 : claim14 := by
  unfold claim14
  constructor
  · intro z0 z1 z2 z3 z4 h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    linear_combination (18876715/168524 : ℝ) * h1 + (9500/42131 : ℝ) * h3 + (7730/42131 : ℝ) * h4 + (3775343/42131 : ℝ) * h13
  · refine ⟨(-18876715/168524 : ℝ), (8448700/42131 : ℝ), (-1978118303/3370480 : ℝ), (5/4 : ℝ), (1 : ℝ), ?_⟩
    norm_num [domain21]

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 ∧ claim4 ∧ claim5 ∧ claim6 ∧ claim7 ∧ claim8 ∧ claim9 ∧ claim10 ∧ claim11 ∧ claim12 ∧ claim13 ∧ claim14 :=
  ⟨check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14⟩

end Generated
#print axioms Generated.constraints
