module

public import PhysicsCAS.CrossMask
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! Exact derivative tests for polynomials over constants.
A nonstationary coordinate is necessarily transcendental over the
constants, so a nonconstant polynomial in that coordinate varies. -/

open Polynomial

variable {L : Type*} [Field L] [CharZero L] {ι : L →+* K} {D : Op K} {x : K}

omit [CharZero L] in
theorem chain (h : ∀ a, D (ι a)=0) (p : L[X]) (x : K) :
    D (p.eval₂ ι x)=p.derivative.eval₂ ι x*D x := by
  induction p using Polynomial.induction_on with
  | C a => simp [h]
  | add p q e f => rw [eval₂_add,map_add,map_add,eval₂_add,e,f,add_mul]
  | monomial n a e =>
    rw [pow_succ,←mul_assoc,derivative_mul,eval₂_mul,dprod,e,eval₂_X,derivative_X,
      eval₂_add,mul_one]
    simp only [eval₂_mul,eval₂_X]
    ring

theorem transcend (h : ∀ a, D (ι a)=0) (m : D x≠0)
    (p : L[X]) (n : p≠0) : p.eval₂ ι x ≠ 0 := by
  by_cases z : p.natDegree=0
  · rw [eq_C_of_natDegree_eq_zero z] at n ⊢
    rw [eval₂_C]
    exact fun e => n (by rw [show p.coeff 0 = 0 from ι.injective (by rw [e,map_zero]),map_zero])
  apply nonzero (D:=D)
  rw [chain h]
  exact mul_ne_zero (transcend h m p.derivative (derivative_ne_zero.mpr z)) m
termination_by p.natDegree
decreasing_by exact natDegree_derivative_lt z

theorem vary (h : ∀ a, D (ι a)=0) (m : D x≠0)
    {p : L[X]} (n : p.natDegree≠0) : D (p.eval₂ ι x)≠0 := by
  rw [chain h]
  exact mul_ne_zero (transcend h m p.derivative (derivative_ne_zero.mpr n)) m

omit [CharZero L] in
theorem silent (h : ∀ a, D (ι a)=0) (m : D x=0) (p : L[X]) :
    D (p.eval₂ ι x)=0 := by rw [chain h,m,mul_zero]

section
variable [DecidableEq L]

def points (s : Finset L) : L[X] := ∏ a ∈ insert 0 s, (X-C a)

omit [CharZero L] in
theorem hits (s : Finset L) {a : L} (u : a∈s) : (points s).eval a=0 := by
  rw [points,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_insert_of_mem u) (by simp)

omit [CharZero L] in
theorem degree_points (s : Finset L) : (points s).natDegree = (insert 0 s).card := by
  rw [points,natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)]
  simp

def mask (s : Finset L) (N : ℕ) := (points s)^(N+1)

omit [CharZero L] in
theorem mask_degree (s : Finset L) (N : ℕ) : (mask s N).natDegree≠0 := by
  rw [mask,natDegree_pow,degree_points]
  exact Nat.mul_ne_zero (by omega) (Finset.card_ne_zero.mpr ⟨0,Finset.mem_insert_self ..⟩)

omit [CharZero L] in
theorem dark (s : Finset L) (N : ℕ) (a : L) (e : a∈s) (j : ℕ) (k : j≤N) :
    (derivative^[j] (mask s N ^ 2)).eval a=0 := by
  rw [mask,←pow_mul]
  obtain ⟨g,r⟩ := pow_sub_dvd_iterate_derivative_pow (points s) ((N+1)*2) j
  rw [r,eval_mul,eval_pow,hits s e,zero_pow (by omega : (N+1)*2-j≠0),zero_mul]

end

end Cross
