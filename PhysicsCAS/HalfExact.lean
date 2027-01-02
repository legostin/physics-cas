module

public import PhysicsCAS.HalfCover
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 2500000
@[expose] public section
noncomputable section
namespace CopyBound.Half
open Matrix Finset Nearest
open scoped ComplexConjugate ComplexOrder

/-! Equality in the universal half-power approximation bound. -/

variable {Q : Tensor}

theorem round_size (h : IsRound Q) (z : Vector3) :
    size (Q *ᵥ z) = power Q / 3 * size z := by
  apply Complex.ofReal_injective
  rw [←sz_mul,h,smul_mulVec,one_mulVec,dotProduct_smul,sz_dot]
  push_cast
  rfl

theorem copy_pair (t : Q.trace=0) (a : ℂ) (z : Vector3) :
    pairing Q (copy a z)=conj (quad Q (star z))*a := by
  rw [←line_pair,star_star,copy]
  have e : pairing Q (shift a z•(1:Tensor))=0 := by
    simp [trace,Fin.sum_univ_succ] at t
    simp [pairing,Fin.sum_univ_succ]
    have f := congrArg (conj : ℂ → ℂ) t
    simp only [map_add,map_zero] at f
    linear_combination shift a z*f
  suffices pairing Q (a•line z - shift a z•(1:Tensor)) =
      pairing Q (a•line z)-pairing Q (shift a z•(1:Tensor)) by rw [this,e,sub_zero]
  simp [pairing,mul_sub,sum_sub_distrib]

theorem dot_bound (z : Vector3) : ‖dot z‖^2 ≤ size z^2 := by
  have h := cauchy z z
  simpa [dot,dotProduct,sq] using h

theorem round_bound (t : Q.trace=0) (h : IsRound Q) (a : ℂ) (z : Vector3) :
    power Q/2≤power (Q-copy a z) := by
  by_cases zero : power Q=0
  · rw [zero,zero_div]
    exact nonneg _
  have pos := (nonneg Q).lt_of_ne (Ne.symm zero)
  have m := cauchy (star z) (Q *ᵥ star z)
  rw [round_size h,sz_star] at m
  have l : ‖quad Q (star z)‖^2 ≤ power Q/2*(size z^2-‖dot z‖^2/3) := by
    unfold quad
    linarith only [m,mul_le_mul_of_nonneg_left (dot_bound z) pos.le]
  have gain := savings (A:=‖a‖) (by positivity : 0<power Q/2) l
  have pair := Complex.re_le_norm (pairing Q (copy a z))
  rw [copy_pair t,norm_mul,Complex.norm_conj] at pair
  rw [Nearest.residual,power_copy,copy_pair t]
  linarith only [pair,gain]

def Errors (Q : Tensor) := {x : ℝ | ∃ R : Tensor, Fits R ∧ power (Q-R)=x}

theorem equality (s : Q.IsSymm) (t : Q.trace=0) :
    IsLeast (Errors Q) (power Q/2) ↔ IsRound Q := by
  constructor
  · exact fun f => necessary s t (fun R h => f.2 ⟨R,h,rfl⟩)
  intro h
  have low : ∀ x∈Errors Q, power Q/2≤x := by
    rintro _ ⟨_,⟨a,z,_,rfl⟩,rfl⟩
    exact round_bound t h a z
  obtain ⟨R,f,k⟩ := half_power s t
  exact ⟨⟨R,f,k.antisymm (low _ ⟨R,f,rfl⟩)⟩,fun _ h => low _ h⟩

theorem strict_iff (s : Q.IsSymm) (t : Q.trace=0) :
    (∃ R, Fits R ∧ power (Q-R)<power Q/2) ↔ ¬ IsRound Q := by
  constructor
  · rintro ⟨R,f,k⟩ h
    exact k.not_ge (((equality s t).mpr h).2 ⟨R,f,rfl⟩)
  intro h
  by_contra! b
  exact h (necessary s t b)

def extreme : Tensor := !![1,0,0;0,omega,0;0,0,conj omega]

theorem sharp :
    extreme.IsSymm ∧ extreme.trace=0 ∧ power extreme=3 ∧ IsLeast (Errors extreme) (3/2) := by
  have s : extreme.IsSymm := by
    unfold Matrix.IsSymm
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [extreme]
  have t : extreme.trace=0 := by
    simpa [trace,extreme,Fin.sum_univ_succ,add_assoc] using omega_sum
  have p : power extreme=3 := by
    norm_num [power,extreme,Fin.sum_univ_succ,norm_omega]
  refine ⟨s,t,p,?_⟩
  rw [←p,equality s t,IsRound,p]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [extreme,Matrix.mul_apply,Fin.sum_univ_succ,omega_conj,
      show conj omega*omega=1 by rw [mul_comm,omega_conj]]

end CopyBound.Half
