module

public import PhysicsCAS.GainNormal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 2800000
@[expose] public section
noncomputable section
namespace CopyBound.Gain
open Matrix Finset Nearest Half
open scoped ComplexConjugate

/-! Turn the improved singular-vector lower bound into an actual fit. -/

def allowance (Q : Tensor) := power Q/2 - ‖I₂ Q‖/4

theorem shifted_cost (Q : Tensor) {x : Vector3} (u : size x=1) :
    size (shifted Q (inner Q x/2) *ᵥ x) =
      size (Q *ᵥ x) + 5*‖inner Q x/2‖^2 := by
  have v : star (Q *ᵥ x) ⬝ᵥ x = conj (inner Q x) := by
    simp [inner,dotProduct,mul_comm]
  apply Complex.ofReal_injective
  rw [←sz_dot,shifted,add_mulVec,smul_mulVec,one_mulVec,star_add,star_smul,
    add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_smul,smul_dotProduct,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    sz_dot,sz_dot,v,u]
  change _ + (_ * inner Q x+_) = _
  push_cast
  rw [←Complex.conj_mul',Complex.star_def]
  simp only [map_div₀,map_ofNat]
  ring

theorem bound {Q : Tensor} (g : Q.IsSymm) (t : Q.trace=0) :
    ∃ R, Fits R ∧ power (Q-R) ≤ allowance Q := by
  obtain ⟨x,u,h⟩ := good g t
  have n : x≠0 := fun e => by simp [e,size] at u
  obtain ⟨R,f,v⟩ := improve t (inner Q x/2) n (shift_symm g _)
  refine ⟨R,f,v.trans ?_⟩
  rw [shifted_cost Q u,u,div_one,norm_div,Complex.norm_ofNat,allowance]
  linarith only [h]


end CopyBound.Gain
