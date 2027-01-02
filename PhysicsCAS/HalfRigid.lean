module

public import PhysicsCAS.HalfTest
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
set_option maxHeartbeats 2500000
@[expose] public section
noncomputable section
namespace CopyBound.Half
open Matrix Finset Nearest
open scoped ComplexConjugate ComplexOrder

/-! Rigidity of the three-phase test. A zero determinant of the signal is
allowed. In that case test one more scale instead of dividing by it. -/

def IsRound (Q : Tensor) := Qᴴ*Q=((power Q:ℂ)/3)•(1:Tensor)

theorem root3 (d : ℂ) : ∃ c : ℂ, c^3=d :=
  ⟨_,Complex.cpow_nat_inv_pow d (by decide : 3≠0)⟩

variable {Q : Tensor}

theorem spread_zero (h : ∀ c, 0≤budget Q c) : spread Q=0 := by
  by_contra z
  have p : 0<spread Q := lt_of_le_of_ne (nonneg _) (Ne.symm z)
  by_cases d : Q.det=0
  · let r := Real.sqrt (Real.sqrt (spread Q))
    have pr : 0<r := by unfold r; positivity
    have id : r^4=spread Q := by
      change Real.sqrt (Real.sqrt (spread Q)) ^ 4 = spread Q
      rw [show 4=2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt p.le]
    have a := h (r:ℂ)
    rw [budget,d,sub_zero,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pr,←id] at a
    nlinarith only [a,sq_nonneg ‖coeff Q Qᴴ‖,pow_pos pr 6]
  obtain ⟨c,e⟩ := root3 Q.det
  have x : c≠0 := by intro eq; apply d; rw [←e,eq]; norm_num
  have k := h c
  rw [budget,e,sub_self,norm_zero] at k
  linarith only [k,sq_nonneg ‖coeff Q Qᴴ‖,mul_pos (pow_pos (norm_pos_iff.mpr x) 2) p]

theorem balanced (e : centered Q=0) :
    Q*Qᴴ+Qᴴ*Q=(2*(power Q:ℂ)/3)•(1:Tensor) := by
  rw [centered,central,sub_eq_zero] at e
  ext i j : 1
  have h := congrArg (fun (X : Tensor) => X i j) e
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at h ⊢
  linear_combination -h

theorem normal (tr : Q.trace=0) (h : Q.det≠0) (e : centered Q=0) :
    Q*Qᴴ=Qᴴ*Q := by
  have square : Q*Q*Qᴴ=Qᴴ*(Q*Q) := by
    calc
      _ = Q*(Q*Qᴴ+Qᴴ*Q) - Q*Qᴴ*Q := by noncomm_ring
      _ = (Q*Qᴴ+Qᴴ*Q)*Q - Q*Qᴴ*Q := by
        rw [balanced e,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul]
      _ = _ := by noncomm_ring
  have k : Q.adjugate*Qᴴ=Qᴴ*Q.adjugate := by
    conv_lhs => rw [adj_formula Q,tr,zero_smul,sub_zero]
    conv_rhs => rw [adj_formula Q,tr,zero_smul,sub_zero]
    rw [Matrix.add_mul,Matrix.mul_add,square,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
  have f : Q.det•(Q*Qᴴ) = Q.det•(Qᴴ*Q) := by
    calc
      _ = Q*(Qᴴ*Q.adjugate)*Q := by
        rw [Matrix.mul_assoc,Matrix.mul_assoc,adjugate_mul,Matrix.mul_smul,mul_one,Matrix.mul_smul]
      _ = _ := by rw [←k,←Matrix.mul_assoc,mul_adjugate,Matrix.smul_mul,one_mul,Matrix.smul_mul]
  exact (smul_right_injective _ h) f

theorem rigidity (tr : Q.trace=0) (h : ∀ c, (trial Q c).PosSemidef) :
    IsRound Q := by
  have z := spread_zero (budget_nonneg tr h)
  have e : centered Q=0 := power_zero z
  by_cases p : power Q=0
  · rw [IsRound,p,power_zero p]
    simp
  have n : Q.det≠0 := by
    intro bad
    have l := central_det tr
    have a := sub_eq_zero.mp (show central Q-((power Q:ℂ)/3)•(1:Tensor)=0 from e)
    rw [a,det_smul,det_one,mul_one,Fintype.card_fin,bad,norm_zero] at l
    have b := congrArg Complex.re l
    norm_cast at b
    have pos := (nonneg Q).lt_of_ne (Ne.symm p)
    nlinarith [pow_pos pos 3,sq_nonneg ‖coeff Q Qᴴ‖]
  have a := balanced e
  rw [normal tr n e] at a
  unfold IsRound
  ext i j : 1
  have f := congrArg (fun (X : Tensor) => X i j) a
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at f ⊢
  linear_combination f/2

end CopyBound.Half
