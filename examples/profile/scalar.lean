-- Bounds for arbitrary real profiles satisfying the listed observations.
-- Python checks compilation, profile witnesses and local projections.
import PhysicsCAS.Profile

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ (f : ℝ → ℝ) (z0 z1 : ℝ), (1 : ℝ) * z0 ≤ (1/5000 : ℝ) →
  ((4493572139/309921390000 : ℝ) + (-1 : ℝ) * z0 + (-1 : ℝ) * z1) ≤ f (251/1000 : ℝ) →
  (∀ x : ℝ, f x = 0) →
  (-1 : ℝ) * z1 ≤ (-4431587861/309921390000 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro f z0 z1 h0 h1 h2
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * h1 + (1 : ℝ) * (h2 (251/1000 : ℝ))

def claim1 : Prop :=
  ∀ (f : ℝ → ℝ) (z0 z1 : ℝ), (1 : ℝ) * z0 ≤ (1/5000 : ℝ) →
  f (249/1000 : ℝ) ≤ ((4680892861/309728610000 : ℝ) + (-1 : ℝ) * z0 + (1 : ℝ) * z1) →
  (∃ m : ℝ, ∀ x : ℝ, f x = m*x) →
  ((1292004769/183747690000 : ℝ) + (-1 : ℝ) * z0 + (-1 : ℝ) * z1) ≤ f (101/1000 : ℝ) →
  (-1 : ℝ) * z1 ≤ (-3422073594432907/6147892226865375000 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro f z0 z1 h0 h1 h2 h3
  have c0 := Profile.ray h2 (101/1000 : ℝ) (249/1000 : ℝ) (249/101 : ℝ) (by norm_num)
  linear_combination (74/175 : ℝ) * h0 + (101/350 : ℝ) * h1 + (101/350 : ℝ) * c0 + (249/350 : ℝ) * h3

def claim2 : Prop :=
  ∀ (z0 z1 : ℝ), 0 ≤ z1 →
  (-1 : ℝ) * z1 ≤ (0 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro z0 z1 h0
  linear_combination (1 : ℝ) * h0

def claim3 : Prop :=
  ∀ (f : ℝ → ℝ) (z0 z1 : ℝ), f (149/1000 : ℝ) ≤ ((0 : ℝ) + (-1 : ℝ) * z0 + (1 : ℝ) * z1) →
  ConcaveOn ℝ (Set.Ici 0) f →
  ((4493572139/309921390000 : ℝ) + (-1 : ℝ) * z0) ≤ f (251/1000 : ℝ) →
  ((1292004769/183747690000 : ℝ) + (-1 : ℝ) * z0) ≤ f (101/1000 : ℝ) →
  (-1 : ℝ) * z1 ≤ (-662350940214011/70305357400110000 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro f z0 z1 h0 h1 h2 h3
  have c0 := Profile.chord h1 (101/1000 : ℝ) (149/1000 : ℝ) (251/1000 : ℝ) (17/25 : ℝ) (8/25 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * c0 + (8/25 : ℝ) * h2 + (17/25 : ℝ) * h3

def claim4 : Prop :=
  (-1/10000 : ℝ) + (662350940214011/70305357400110000 : ℝ) = (327660202237/35152678700055 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  ∀ (f : ℝ → ℝ) (z0 z1 : ℝ), f (99/1000 : ℝ) ≤ ((1369136831/183668310000 : ℝ) + (-1 : ℝ) * z0) →
  ConcaveOn ℝ (Set.Ici 0) f →
  ((0 : ℝ) + (-1 : ℝ) * z0 + (1 : ℝ) * z1) ≤ f (151/1000 : ℝ) →
  0 ≤ f (0 : ℝ) →
  0 ≤ z0 →
  (1 : ℝ) * z1 ≤ (206739661481/18183162690000 : ℝ)

private theorem check5 : claim5 := by
  unfold claim5
  intro f z0 z1 h0 h1 h2 h3 h4
  have c0 := Profile.chord h1 (0 : ℝ) (99/1000 : ℝ) (151/1000 : ℝ) (52/151 : ℝ) (99/151 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linear_combination (151/99 : ℝ) * h0 + (151/99 : ℝ) * c0 + (1 : ℝ) * h2 + (52/99 : ℝ) * h3 + (52/99 : ℝ) * h4

def claim6 : Prop :=
  (-1/10000 : ℝ) + (206739661481/18183162690000 : ℝ) = (51230336303/4545790672500 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  ∀ (f : ℝ → ℝ) (z0 z1 : ℝ), f (149/1000 : ℝ) ≤ ((0 : ℝ) + (-1 : ℝ) * z0 + (1 : ℝ) * z1) →
  MonotoneOn f (Set.Ici 0) →
  ((1292004769/183747690000 : ℝ) + (-1 : ℝ) * z0) ≤ f (101/1000 : ℝ) →
  (-1 : ℝ) * z1 ≤ (-1292004769/183747690000 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  intro f z0 z1 h0 h1 h2
  have c0 := Profile.order h1 (101/1000 : ℝ) (149/1000 : ℝ) (by norm_num) (by norm_num)
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * c0 + (1 : ℝ) * h2

def claim8 : Prop :=
  (-1/10000 : ℝ) + (1292004769/183747690000 : ℝ) = (127363/18374769 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  ∀ (f : ℝ → ℝ) (z0 z1 : ℝ), f (199/1000 : ℝ) ≤ ((57764153/4141530000 : ℝ) + (-1 : ℝ) * z0) →
  MonotoneOn f (Set.Ici 0) →
  ((0 : ℝ) + (-1 : ℝ) * z0 + (1 : ℝ) * z1) ≤ f (151/1000 : ℝ) →
  (1 : ℝ) * z1 ≤ (57764153/4141530000 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  intro f z0 z1 h0 h1 h2
  have c0 := Profile.order h1 (151/1000 : ℝ) (199/1000 : ℝ) (by norm_num) (by norm_num)
  linear_combination (1 : ℝ) * h0 + (1 : ℝ) * c0 + (1 : ℝ) * h2

def claim10 : Prop :=
  (-1/10000 : ℝ) + (57764153/4141530000 : ℝ) = (5735/414153 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

theorem constraints : (((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) ∧ ((claim5 ∧ (claim6 ∧ claim7)) ∧ (claim8 ∧ (claim9 ∧ claim10)))) :=
  ⟨⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩, ⟨⟨check5, ⟨check6, check7⟩⟩, ⟨check8, ⟨check9, check10⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Profile.box
#print axioms Profile.order
#print axioms Profile.chord
#print axioms Profile.ray
#print axioms Profile.radial
#print axioms Profile.mass
#print axioms Profile.nfw
