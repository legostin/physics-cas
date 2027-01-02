module

public import PhysicsCAS.CrossPolynomial
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! Polynomial interpolation with a different derivative order at
each site. Orders include the value, index zero. -/

open Polynomial

variable {L : Type*} [Field L] [CharZero L]

def capacity (s : Finset L) (n : L → ℕ) := ∑ a ∈ s, (n a + 1)

def invisibleTerm (s : Finset L) (n : L → ℕ) : L[X] :=
  ∏ a ∈ s, (X-C a)^(n a+1)

def Same (s : Finset L) (n : L → ℕ) (p q : L[X]) :=
  ∀ a∈s, ∀ j≤n a, (derivative^[j] p).eval a=(derivative^[j] q).eval a

omit [CharZero L] in
theorem term_monic (s : Finset L) (n : L → ℕ) : Polynomial.Monic (invisibleTerm s n) :=
  monic_prod_of_monic _ _ (fun a _ => (monic_X_sub_C a).pow _)

omit [CharZero L] in
theorem term_degree (s : Finset L) (n : L → ℕ) :
    (invisibleTerm s n).natDegree=capacity s n := by
  rw [invisibleTerm,natDegree_prod_of_monic _ _ (fun a _ => (monic_X_sub_C a).pow _)]
  simp [natDegree_pow,capacity]

omit [CharZero L] in
theorem term_pos {s : Finset L} (n : L → ℕ) (h : s.Nonempty) :
    (invisibleTerm s n).natDegree≠0 := by
  rw [term_degree,capacity]
  exact (Finset.sum_pos (fun _ _ => Nat.succ_pos _) h).ne'

omit [CharZero L] in
theorem term_zero (s : Finset L) (n : L → ℕ) {a : L} (m : a∈s) {j : ℕ} (h : j≤n a) :
    (derivative^[j] (invisibleTerm s n)).eval a=0 := by
  have t : (X-C a)^(n a+1) ∣ invisibleTerm s n :=
    Finset.dvd_prod_of_mem (fun a => (X-C a)^(n a+1)) m
  obtain ⟨r,e⟩ := pow_sub_dvd_iterate_derivative_of_pow_dvd j t
  rw [e,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self,
    zero_pow (by omega : n a+1-j ≠ 0),zero_mul]

theorem same_unique {s : Finset L} {n : L → ℕ} {p q : L[X]}
    (e : Same s n p q) (a : p.natDegree<capacity s n) (b : q.natDegree<capacity s n) :
    p=q := by
  by_contra w
  have g := sub_ne_zero.mpr w
  have k : invisibleTerm s n ∣ p-q := by
    apply Finset.prod_dvd_of_coprime
    · intro u _ v _ d
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne d).isUnit).pow
    intro u h
    have i : n u < rootMultiplicity u (p-q) := by
      apply lt_rootMultiplicity_of_isRoot_iterate_derivative g
      intro j m
      rw [IsRoot,iterate_derivative_sub,eval_sub,e u h j m,sub_self]
    exact (pow_dvd_pow _ i).trans (pow_rootMultiplicity_dvd _ _)
  have d := (term_monic s n).natDegree_le_of_dvd g k
  rw [term_degree] at d
  exact (lt_irrefl _) (d.trans_lt ((natDegree_sub_le _ _).trans_lt (max_lt a b)))

theorem count_iff (s : Finset L) (n : L → ℕ) (D : ℕ) :
    (∀ p q : L[X], p.natDegree≤D → q.natDegree≤D → Same s n p q → p=q) ↔
    D<capacity s n := by
  constructor
  · intro r
    by_contra! w
    apply (term_monic s n).ne_zero
    apply r _ _ (by rw [term_degree];exact w) (by simp)
    intro a k j b
    rw [term_zero _ _ k b]
    simp [iterate_map_zero]
  exact fun k _ _ a b e => same_unique e (a.trans_lt k) (b.trans_lt k)

end Cross
