-- Bounds for arbitrary real profiles satisfying the listed observations.
-- Python checks compilation, profile witnesses and local projections.
import PhysicsCAS.Profile

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ (f : ℝ → ℝ) (z0 z1 z2 : ℝ), (1 : ℝ) * z1 ≤ (294566975000000/1275319501793841 : ℝ) →
  (-1 : ℝ) * z0 + (3/10 : ℝ) * z1 ≤ (0 : ℝ) →
  f (169/625 : ℝ) ≤ ((4858297957539/70922057500 : ℝ) + (-2908477/250000 : ℝ) * z0 + (-36517/15625 : ℝ) * z1 + (40768/625 : ℝ) * z2) →
  ConcaveOn ℝ (Set.Ici 0) f →
  ((307071672900222/17730514375 : ℝ) + (-253201329/250000 : ℝ) * z0 + (-422150049/250000 : ℝ) * z1 + (-50713641/2500 : ℝ) * z2) ≤ f (16641/625 : ℝ) →
  0 ≤ f (0 : ℝ) →
  (-1 : ℝ) * z2 ≤ (-12893793729169/33610596062539 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro f z0 z1 z2 h0 h1 h2 h3 h4 h5
  have c0 := Profile.chord h3 (0 : ℝ) (169/625 : ℝ) (16641/625 : ℝ) (16472/16641 : ℝ) (169/16641 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linear_combination (59568481/1121475500 : ℝ) * h0 + (278719/56073775 : ℝ) * h1 + (107500/29158363 : ℝ) * h2 + (107500/29158363 : ℝ) * c0 + (32500/868022037 : ℝ) * h4 + (41180000/11284286481 : ℝ) * h5

def claim1 : Prop :=
  ∀ (z0 z1 z2 : ℝ), 0 ≤ z2 →
  (-1 : ℝ) * z2 ≤ (0 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro z0 z1 z2 h0
  linear_combination (1 : ℝ) * h0

theorem constraints : (claim0 ∧ claim1) :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms Profile.box
#print axioms Profile.order
#print axioms Profile.chord
#print axioms Profile.ray
#print axioms Profile.radial
#print axioms Profile.mass
#print axioms Profile.nfw
