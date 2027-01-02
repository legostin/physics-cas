module

public import PhysicsCAS.DuoRankBase
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace Cross.Duo

variable {K : Type*} [Field K] [CharZero K]

/-! A moving pole has an infinite derivative span. The proof
is field-local, with no assumption on sampling, branch choices
or representability by rational functions of the phases. -/

open Polynomial Submodule

variable {D E : Op K} {x y : K}

theorem moving_powers (h : E x≠0) :
    LinearIndependent (constants E) (fun n : ℕ => x^n) := by
  rw [linearIndependent_iff']
  intro s c i n hn
  let p : (constants E)[X] := ∑ j ∈ s, C (c j) * X^j
  have g : p.eval₂ (constants E).subtype x = 0 := by
    simp only [p,eval₂_finsetSum,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
    exact i
  have z : p=0 := by
    by_contra a
    exact transcend (ι:=(constants E).subtype) (fun t => t.property) h p a g
  have t := congrArg (fun q : (constants E)[X] => q.coeff n) z
  simpa [p,finsetSum_coeff,coeff_C_mul_X_pow,hn] using t

theorem pole (h : E x≠0) (a : y≠0) (b : E y=0) (e : D x=y*x^2) :
    ¬ Bounded D E x := by
  rintro ⟨V,⟨s,rfl⟩,hx,u⟩
  have step (n : ℕ) : x^(n+1) ∈ span (constants E) (s : Set K) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      have f := u _ ih
      have k : (↑(n+1:ℕ):K)*y≠0 :=
        mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) a
      have l : E ((↑(n+1:ℕ):K)*y) = 0 := by rw [dprod,E.map_natCast,b];ring
      have t : D (x^(n+1))=((↑(n+1:ℕ):K)*y)*x^(n+1+1) := by
        rw [D.leibniz_pow,Nat.add_sub_cancel,e,nsmul_eq_mul,smul_eq_mul,pow_succ,pow_succ]
        ring
      rw [t] at f
      have g := scale (zero_inverse E l) f
      rwa [inv_mul_cancel_left₀ k] at g
  have i := (moving_powers h).comp _ Nat.succ_injective
  let inst : Finite ℕ := LinearIndependent.finite_of_le_span_finite _ i (s : Set K) (by
    rintro _ ⟨n,rfl⟩
    exact step n)
  exact not_finite ℕ

theorem cauchy (i : D x≠0) (j : E x=0) (k : D y=0) (l : E y≠0)
    (swap : Function.Commute D E) : ¬ Bounded D E (x-y)⁻¹ := by
  have n : x-y≠0 := nonzero (D:=D) (by rwa [map_sub,k,sub_zero])
  have h : E (x-y)⁻¹≠0 := by
    intro z
    have g := zero_inverse _ z
    rw [inv_inv,map_sub,j,zero_sub,neg_eq_zero] at g
    exact l g
  apply pole h (neg_ne_zero.mpr i) (by rw [map_neg,←swap,j,map_zero,neg_zero])
  have g := congrArg D (inv_mul_cancel₀ n)
  rw [dprod,map_sub,k,sub_zero,D.map_one_eq_zero] at g
  apply mul_right_cancel₀ n
  rw [sq,mul_assoc,mul_assoc,inv_mul_cancel₀ n]
  linear_combination g

theorem no_inverse {m : K} (i : D x≠0) (j : E x=0) (k : D y=0) (l : E y≠0)
    (u : D m=0) (v : E m=0) (n : m≠0)
    (swap : Function.Commute D E) : ¬ Bounded D E (x*y-m)⁻¹ := by
  intro z
  have b := nonzero i
  have d : D (m/x)≠0 := by
    intro h
    have g := congrArg D (div_mul_cancel₀ m b)
    rw [dprod,h,u,zero_mul,zero_add] at g
    exact (mul_ne_zero (div_ne_zero n b) i) g
  apply cauchy d (ddiv E v j) k l swap
  have e : m/x-y=(x*y-m)*(-x⁻¹) := by field_simp;ring
  rw [e,mul_inv,inv_neg,inv_inv]
  exact z.mul (left swap j).neg

theorem few_products (swap : Function.Commute D E) {ι : Type*} (t : Finset ι)
    (a b : ι → K) (i : ∀ m ∈ t, E (a m)=0) (j : ∀ m ∈ t, D (b m)=0) :
    Bounded D E (∑ m ∈ t, a m*b m) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact left swap (map_zero E)
  | @insert m t h ih =>
    rw [Finset.sum_insert h]
    simp only [Finset.forall_mem_insert] at i j
    exact ((left swap i.1).mul (right swap j.1)).add (ih i.2 j.2)


end Cross.Duo
