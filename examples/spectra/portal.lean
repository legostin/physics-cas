-- Exact claims about the compiled inequalities over real coefficients.
-- Physical assumptions, the data and construction of the matrix are external.
import PhysicsCAS
import PhysicsCAS.Spectra

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 : ℝ, (-1 : ℝ) * z1 + (1 : ℝ) * z6 = 0 → (-1 : ℝ) * z1 + (1 : ℝ) * z4 = 0 → (-1 : ℝ) * z0 + (1 : ℝ) * z5 = 0 → (3 : ℝ) * z0 + (9 : ℝ) * z1 = 0 → (1 : ℝ) * z4 + (1 : ℝ) * z5 + (2 : ℝ) * z6 = 0

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 z3 z4 z5 z6 h0 h1 h2 h4
  linear_combination (2 : ℝ) * h0 + (1 : ℝ) * h1 + (1 : ℝ) * h2 + (1/3 : ℝ) * h4

def claim1 : Prop :=
  ∀ z0 : ℝ, (6 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-3 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-3 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (3 : ℝ) * ((-1 : ℝ) * z0)^1 + (9 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (54 : ℝ) * ((-1 : ℝ) * z0)^1 + (18 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-36 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-108 : ℝ) * ((-1 : ℝ) * z0)^1 + (-144 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (6 : ℝ) * ((-1 : ℝ) * z0)^1 + (18 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-2 : ℝ) * ((-1 : ℝ) * z0)^1 + (-1 : ℝ) * ((-1 : ℝ) * z0)^1 + (-9 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-3 : ℝ) * ((-1 : ℝ) * z0)^1 + (-9 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (-18 : ℝ) * ((-1 : ℝ) * z0)^2 + (18 : ℝ) * ((1/3 : ℝ) * z0)^2 + (18 : ℝ) * ((1/3 : ℝ) * z0)^2 + (18 : ℝ) * ((-1 : ℝ) * z0)^2 + (-36 : ℝ) * ((1/3 : ℝ) * z0)^2 = 0 ∧
  (6 : ℝ) * ((-1 : ℝ) * z0)^3 + (18 : ℝ) * ((1/3 : ℝ) * z0)^3 + (-2 : ℝ) * ((-1 : ℝ) * z0)^3 + (-1 : ℝ) * ((-1 : ℝ) * z0)^3 + (-9 : ℝ) * ((1/3 : ℝ) * z0)^3 + (-3 : ℝ) * ((-1 : ℝ) * z0)^3 + (-9 : ℝ) * ((1/3 : ℝ) * z0)^3 = 0 ∧
  (-1 : ℝ) * ((1/3 : ℝ) * z0)^1 + (1 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (-1 : ℝ) * ((1/3 : ℝ) * z0)^1 + (1 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (-1 : ℝ) * ((-1 : ℝ) * z0)^1 + (1 : ℝ) * ((-1 : ℝ) * z0)^1 = 0 ∧
  (-1 : ℝ) * ((-1 : ℝ) * z0)^1 + (1 : ℝ) * ((-1 : ℝ) * z0)^1 = 0 ∧
  (-1 : ℝ) * ((-1 : ℝ) * z0)^1 + (1 : ℝ) * ((-1 : ℝ) * z0)^1 = 0 ∧
  (1 : ℝ) * ((1/3 : ℝ) * z0)^1 + (1 : ℝ) * ((-1 : ℝ) * z0)^1 + (2 : ℝ) * ((1/3 : ℝ) * z0)^1 = (0 : ℝ) ∧
  (2 : ℝ) * ((1/3 : ℝ) * z0)^1 + (1 : ℝ) * ((1/3 : ℝ) * z0)^1 = (1 : ℝ) * z0

private theorem check1 : claim1 := by
  unfold claim1
  intro z0
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

def claim2 : Prop :=
  ∀ z0 : ℝ, (6 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-3 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-3 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (3 : ℝ) * ((-1 : ℝ) * z0)^1 + (9 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (54 : ℝ) * ((-1 : ℝ) * z0)^1 + (18 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-36 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-108 : ℝ) * ((-1 : ℝ) * z0)^1 + (-144 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (6 : ℝ) * ((-1 : ℝ) * z0)^1 + (18 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-2 : ℝ) * ((-4 : ℝ) * z0)^1 + (-1 : ℝ) * ((5 : ℝ) * z0)^1 + (-9 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-3 : ℝ) * ((-1 : ℝ) * z0)^1 + (-9 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (-18 : ℝ) * ((-1 : ℝ) * z0)^2 + (18 : ℝ) * ((1/3 : ℝ) * z0)^2 + (18 : ℝ) * ((1/3 : ℝ) * z0)^2 + (18 : ℝ) * ((-1 : ℝ) * z0)^2 + (-36 : ℝ) * ((1/3 : ℝ) * z0)^2 = 0 ∧
  (6 : ℝ) * ((-1 : ℝ) * z0)^3 + (18 : ℝ) * ((1/3 : ℝ) * z0)^3 + (-2 : ℝ) * ((-4 : ℝ) * z0)^3 + (-1 : ℝ) * ((5 : ℝ) * z0)^3 + (-9 : ℝ) * ((1/3 : ℝ) * z0)^3 + (-3 : ℝ) * ((-1 : ℝ) * z0)^3 + (-9 : ℝ) * ((1/3 : ℝ) * z0)^3 = 0 ∧
  (-1 : ℝ) * ((1/3 : ℝ) * z0)^1 + (1 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (-1 : ℝ) * ((1/3 : ℝ) * z0)^1 + (1 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (-1 : ℝ) * ((-1 : ℝ) * z0)^1 + (1 : ℝ) * ((-1 : ℝ) * z0)^1 = 0 ∧
  (-1 : ℝ) * ((-1 : ℝ) * z0)^1 + (1 : ℝ) * ((-4 : ℝ) * z0)^1 + (6 : ℝ) * ((1/3 : ℝ) * z0)^1 + (3 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (-1 : ℝ) * ((-1 : ℝ) * z0)^1 + (1 : ℝ) * ((5 : ℝ) * z0)^1 + (-12 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-6 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (1 : ℝ) * ((1/3 : ℝ) * z0)^1 + (1 : ℝ) * ((-1 : ℝ) * z0)^1 + (2 : ℝ) * ((1/3 : ℝ) * z0)^1 = (0 : ℝ) ∧
  (2 : ℝ) * ((1/3 : ℝ) * z0)^1 + (1 : ℝ) * ((1/3 : ℝ) * z0)^1 = (1 : ℝ) * z0

private theorem check2 : claim2 := by
  unfold claim2
  intro z0
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

def claim3 : Prop :=
  ∀ (s p : Finset ℕ) (m w : ℕ → ℝ) (v d : ℝ),
  (∀ i ∈ s, 0 ≤ m i) → (∀ i ∈ s, 0 ≤ w i) → p ⊆ s →
  (∀ i ∈ p, m i ≤ (1/2 : ℝ) ∨ (3/2 : ℝ) ≤ m i) →
  d ≤ Spectra.gap (1 : ℝ) (1 : ℝ) (2 : ℝ) (4 : ℝ) (1/2 : ℝ) → d ≤ Spectra.gap (1 : ℝ) (1 : ℝ) (2 : ℝ) (4 : ℝ) (3/2 : ℝ) →
  d * (∑ i ∈ p, w i) ≤
    (Spectra.reading s m w v (1 : ℝ) (1 : ℝ) (1 : ℝ) - Spectra.reading s m w v (1 : ℝ) (1 : ℝ) (2 : ℝ)) / Spectra.width (1 : ℝ) (1 : ℝ) (2 : ℝ) -
    (Spectra.reading s m w v (1 : ℝ) (1 : ℝ) (1 : ℝ) - Spectra.reading s m w v (1 : ℝ) (1 : ℝ) (4 : ℝ)) / Spectra.width (1 : ℝ) (1 : ℝ) (4 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro s p m w v d hm hw sub off hl hu
  exact Spectra.tail_bound (M:=(1 : ℝ)) (a:=(1 : ℝ)) (b:=(2 : ℝ)) (c:=(4 : ℝ)) s m w v
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm hw p sub
    (1/2 : ℝ) (3/2 : ℝ) d (by norm_num) (by norm_num) off hl hu

def claim4 : Prop :=
  ∀ z : ℝ, (0 : ℝ) = (0 : ℝ) ∧
  (0 : ℝ) = (0 : ℝ) ∧
  (0 : ℝ) = (0 : ℝ) ∧
  (1/9 : ℝ) = (1/9 : ℝ) ∧
  ((1 : ℝ) * z^1 + (43/16 : ℝ) * z^0) * (0 : ℝ) + ((-9/4 : ℝ) * z^0) * (0 : ℝ) = (z + (1 : ℝ)) * (0 : ℝ) ∧
  ((1 : ℝ) * z^1 + (43/16 : ℝ) * z^0) * (4/15 : ℝ) + ((-9/4 : ℝ) * z^0) * (1/5 : ℝ) = (z + (1 : ℝ)) * (4/15 : ℝ) ∧
  ((-9/4 : ℝ) * z^0) * (0 : ℝ) + ((1 : ℝ) * z^1 + (4 : ℝ) * z^0) * (0 : ℝ) = (z + (1 : ℝ)) * (0 : ℝ) ∧
  ((-9/4 : ℝ) * z^0) * (4/15 : ℝ) + ((1 : ℝ) * z^1 + (4 : ℝ) * z^0) * (1/5 : ℝ) = (z + (1 : ℝ)) * (1/5 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro z
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

def claim5 : Prop :=
  ∀ z : ℝ, (0 : ℝ) = (0 : ℝ) ∧
  (0 : ℝ) = (0 : ℝ) ∧
  (0 : ℝ) = (0 : ℝ) ∧
  (1/9 : ℝ) = (1/9 : ℝ) ∧
  ((1 : ℝ) * z^1 + (43/16 : ℝ) * z^0) * (0 : ℝ) + ((9/4 : ℝ) * z^0) * (0 : ℝ) = (z + (1 : ℝ)) * (0 : ℝ) ∧
  ((1 : ℝ) * z^1 + (43/16 : ℝ) * z^0) * (-4/15 : ℝ) + ((9/4 : ℝ) * z^0) * (1/5 : ℝ) = (z + (1 : ℝ)) * (-4/15 : ℝ) ∧
  ((9/4 : ℝ) * z^0) * (0 : ℝ) + ((1 : ℝ) * z^1 + (4 : ℝ) * z^0) * (0 : ℝ) = (z + (1 : ℝ)) * (0 : ℝ) ∧
  ((9/4 : ℝ) * z^0) * (-4/15 : ℝ) + ((1 : ℝ) * z^1 + (4 : ℝ) * z^0) * (1/5 : ℝ) = (z + (1 : ℝ)) * (1/5 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  intro z
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 ∧ claim4 ∧ claim5 :=
  ⟨check0, check1, check2, check3, check4, check5⟩

end Generated
#print axioms Generated.constraints
