module

public import PhysicsCAS.ProbeRank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! A sharp lower bound on the number of exact point tests against
polynomials of bounded total degree. It holds for every choice of points. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace PolynomialProbe.Robust

variable {d m : ℕ}

def unpack (w : Fin (offset d) → ℝ) : Coeff :=
  fun k j => if h : offset k+j<offset d then w ⟨_,h⟩ else 0

theorem unpacked (w : Fin (offset d) → ℝ) (q : ∀ k<d, ∀ j≤k, unpack w k j=0) :
    w=0 := by
  funext i
  obtain ⟨k,h,u⟩ := interval i.val
  have a := offset_mono.lt_iff_lt.mp (h.trans_lt i.isLt)
  rw [offset] at u
  have b : offset k+(i.val-offset k)=i.val := Nat.add_sub_of_le h
  have t := q k a (i.val-offset k) (by omega)
  simp [unpack,b] at t
  exact t

def observations (d : ℕ) (z : Fin m → ℂ) : (Fin (offset d) → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun w i := test (unpack w) d (z i)
  map_add' u v := by
    have l (k j : ℕ) : unpack (u+v) k j=unpack u k j + unpack v k j := by
      unfold unpack; split <;> simp
    funext i
    simp only [test,block,l,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c u := by
    have l (k j : ℕ) : unpack (c • u) k j=c * unpack u k j := by
      unfold unpack; split <;> simp
    funext i
    simp only [RingHom.id_apply,test,block,l,Pi.smul_apply,smul_eq_mul,
      Finset.mul_sum,mul_assoc]

theorem necessary (z : Fin m → ℂ)
    (separates : ∀ p : Coeff, (∀ i, test p d (z i)=0) → ∀ k<d, ∀ j≤k, p k j=0) :
    offset d ≤ m := by
  have inject : Function.Injective (observations d z) := by
    rw [injective_iff_map_eq_zero]
    exact fun w hw => unpacked w (separates _ (fun i => congrFun hw i))
  simpa using LinearMap.finrank_le_finrank_of_injective inject

theorem fewer (z : Fin m → ℂ) (short : m<offset d) :
    ∃ p : Coeff, (∀ i, test p d (z i)=0) ∧ ∃ k<d, ∃ j≤k, p k j≠0 := by
  by_contra! h
  exact short.not_ge (necessary z h)

end PolynomialProbe.Robust
