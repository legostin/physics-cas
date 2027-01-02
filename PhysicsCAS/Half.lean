module

public import PhysicsCAS.HalfExact

/-! Sharp uniform approximation by one complex trace-free square. Both
membership and the Frobenius loss are expressed in the tensor coordinates
of PhysicsCAS.Copies. All inputs, including a zero or null signal, are allowed. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace CopyBound.Half
open Matrix Nearest
open scoped ComplexConjugate

/-- A universal budget on the squared residual as a fraction of input power. -/
def Covers (k : ℝ) :=
  ∀ Q : Tensor, Q.IsSymm → Q.trace=0 →
    ∃ R : Tensor, Fits R ∧ power (Q-R)≤k*power Q

theorem optimal (k : ℝ) : Covers k ↔ 1/2 ≤ k := by
  constructor
  · intro h
    obtain ⟨R,f,a⟩ := h extreme sharp.1 sharp.2.1
    have b : 3/2≤power (extreme-R) := sharp.2.2.2.2 ⟨R,f,rfl⟩
    rw [sharp.2.2.1] at a
    linarith
  intro h Q s t
  obtain ⟨R,f,a⟩ := half_power s t
  exact ⟨R,f,a.trans (by linarith only [mul_le_mul_of_nonneg_right h (nonneg Q)])⟩

/-- A single export target includes the uniform bound, exact extremizers,
a nonzero example and the determinant identity. -/
theorem universal :
    (∀ k : ℝ, Covers k ↔ 1/2≤k) ∧
    (∀ Q : Tensor, Q.IsSymm → Q.trace=0 →
      (IsLeast (Errors Q) (power Q/2) ↔ Qᴴ*Q=((power Q:ℂ)/3)•(1:Tensor))) ∧
    (extreme.IsSymm ∧ extreme.trace=0 ∧ power extreme=3 ∧ IsLeast (Errors extreme) (3/2)) ∧
    (∀ Q : Tensor, Q.trace=0 → ∀ c : ℂ,
      (trial Q c).det.re+(trial Q (omega*c)).det.re+(trial Q (conj omega*c)).det.re=
        3*(‖c^3-Q.det‖^2-‖coeff Q Qᴴ‖^2-(3/2)*‖c‖^2*spread Q)) :=
  ⟨optimal,fun _ s t => equality s t,sharp,fun _ => average_re⟩

end CopyBound.Half
