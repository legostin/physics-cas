import PhysicsCAS
import PhysicsCAS.Magnetic

/-!
The local and dense rigidity theorems in PhysicsCAS.Magnetic now derive
the determining equations from the magnetic flow. The original abstract
lemma and the algebraic case split are retained below. Neither the jet
determinant nor the complete case classification has a Lean proof here.
-/

namespace MagneticRigidity

variable {U : Type*} [TopologicalSpace U] {k₁ k₂ s₁ s₂ : U → ℝ}

def regular (k₁ k₂ s₁ s₂ : U → ℝ) : Set U :=
  {p | k₁ p * s₂ p - k₂ p * s₁ p ≠ 0}

def annihilates (k₁ k₂ s₁ s₂ x y : U → ℝ) : Prop :=
  ∀ p, k₁ p * x p + k₂ p * y p = 0 ∧ s₁ p * x p + s₂ p * y p = 0

theorem zero_of_dense (h : Dense (regular k₁ k₂ s₁ s₂))
    {x y : U → ℝ} (hx : Continuous x) (hy : Continuous y)
    (ha : annihilates k₁ k₂ s₁ s₂ x y) : ∀ p, x p = 0 ∧ y p = 0 := by
  have hs : regular k₁ k₂ s₁ s₂ ⊆ {p | x p = 0} ∩ {p | y p = 0} := by
    intro p hp
    change k₁ p * s₂ p - k₂ p * s₁ p ≠ 0 at hp
    obtain ⟨hk, hs⟩ := ha p
    change x p = 0 ∧ y p = 0
    constructor
    · apply (mul_eq_zero.mp (show (k₁ p * s₂ p - k₂ p * s₁ p) * x p = 0 by
        linear_combination s₂ p * hk - k₂ p * hs)).resolve_left hp
    · apply (mul_eq_zero.mp (show (k₁ p * s₂ p - k₂ p * s₁ p) * y p = 0 by
        linear_combination k₁ p * hs - s₁ p * hk)).resolve_left hp
  intro p
  exact closure_minimal hs ((isClosed_eq hx continuous_const).inter
    (isClosed_eq hy continuous_const)) (h p)

-- W and B enter here through their continuous first partial derivatives.
theorem gradients_vanish (h : Dense (regular k₁ k₂ s₁ s₂))
    {wx wy bx by' : U → ℝ}
    (cx : Continuous wx) (cy : Continuous wy) (dx : Continuous bx) (dy : Continuous by')
    (orderZero : annihilates k₁ k₂ s₁ s₂ wx wy)
    (curlWhenFlat : (∀ p, wx p = 0 ∧ wy p = 0) → annihilates k₁ k₂ s₁ s₂ bx by') :
    ∀ p, wx p = 0 ∧ wy p = 0 ∧ bx p = 0 ∧ by' p = 0 := by
  have hw := zero_of_dense h cx cy orderZero
  have hb := zero_of_dense h dx dy (curlWhenFlat hw)
  exact fun p => ⟨(hw p).1, (hw p).2, hb p⟩

-- These three equations are selected coefficients of the c=1 jet determinant
-- after removing nonzero numerical factors. The determinant is checked separately.
theorem angular_branches (a b d : ℝ) (h₁ : d * (2*a*d^2 + b^2) = 0)
    (h₂ : b*d^3 = 0) (h₃ : d = 0 → b^3 = 0) :
    b = 0 ∧ (d = 0 ∨ a = 0) := by
  by_cases hd : d = 0
  · exact ⟨eq_zero_of_pow_eq_zero (h₃ hd), Or.inl hd⟩
  have hb := (mul_eq_zero.mp h₂).resolve_right (pow_ne_zero 3 hd)
  have ha := (mul_eq_zero.mp h₁).resolve_left hd
  rw [hb, zero_pow (by decide : 2 ≠ 0), add_zero] at ha
  have ha' := (mul_eq_zero.mp ha).resolve_right (pow_ne_zero 2 hd)
  exact ⟨hb, Or.inr ((mul_eq_zero.mp ha').resolve_left two_ne_zero)⟩

end MagneticRigidity

#print axioms MagneticRigidity.gradients_vanish
#print axioms MagneticRigidity.angular_branches
#print axioms PhysicsCAS.Magnetic.Cubic.interpolate
#print axioms PhysicsCAS.Magnetic.transport
#print axioms PhysicsCAS.Magnetic.IntegralOn.equations
#print axioms PhysicsCAS.Magnetic.IntegralOn.compatible
#print axioms PhysicsCAS.Magnetic.IntegralOn.tangent
#print axioms PhysicsCAS.Magnetic.necessary_dependence
#print axioms PhysicsCAS.Magnetic.rigidity_of_dense
#print axioms PhysicsCAS.Magnetic.Local.Column.relation
#print axioms PhysicsCAS.Magnetic.Local.rank_two_impossible
#print axioms PhysicsCAS.Magnetic.Local.rank_one_derivative
#print axioms PhysicsCAS.Magnetic.Local.rank_one_impossible
#print axioms PhysicsCAS.Magnetic.rigidity_of_patch_obstruction
