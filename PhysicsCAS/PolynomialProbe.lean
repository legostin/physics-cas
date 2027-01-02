module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic

/-! Exact rejection of any nonzero bivariate law of bounded total degree
from a triangular array of point evaluations. Rows may be arbitrarily irregular. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace PolynomialProbe
open Polynomial

/-- P j is the coefficient of Y^j as a polynomial in X. -/
def Degree (d : ℕ) (P : ℕ → ℝ[X]) := ∀ j ≤ d, (P j).natDegree ≤ d - j

def slice (d : ℕ) (P : ℕ → ℝ[X]) (x : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (d+1), monomial j ((P j).eval x)

def read (d : ℕ) (P : ℕ → ℝ[X]) (x y : ℝ) := (slice d P x).eval y

theorem expand (d : ℕ) (P : ℕ → ℝ[X]) (x y : ℝ) :
    read d P x y = ∑ j ∈ Finset.range (d+1), (P j).eval x*y^j := by
  simp only [read,slice,eval_finsetSum,eval_monomial]

theorem coeffSlice (d : ℕ) (P : ℕ → ℝ[X]) (x : ℝ) (m : ℕ) :
    (slice d P x).coeff m = if m ≤ d then (P m).eval x else 0 := by
  have h (i : ℕ) (r : ℝ) : (monomial i r).coeff m = if i=m then r else 0 := by
    split
    · subst i
      exact coeff_monomial_same ..
    · rename_i t
      exact coeff_monomial_of_ne _ (Ne.symm t)
  simp only [slice,finsetSum_coeff,h,Finset.sum_ite_eq',Finset.mem_range,Nat.lt_succ_iff]

variable {d : ℕ} {P : ℕ → ℝ[X]} {x : ℕ → ℝ} {y : ℕ → ℕ → ℝ}

theorem row {m i : ℕ} (hm : m≤d) (hi : m ≤ i)
    (distinct : Function.Injective (y i))
    (zeros : ∀ j ≤ i, read d P (x i) (y i j)=0)
    (done : ∀ j, m<j → j≤d → P j=0) : (P m).eval (x i)=0 := by
  have bound : (slice d P (x i)).natDegree ≤ m := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [coeffSlice]
    split
    · rename_i h
      simp [done j hj h]
    · rfl
  have allZero : slice d P (x i)=0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (distinct.comp (Fin.val_injective (n:=i+1)))
      (fun j => zeros j (Nat.le_of_lt_succ j.isLt)) (by rw [Fintype.card_fin]; omega)
  simpa [coeffSlice,hm] using congrArg (fun p : ℝ[X] => p.coeff m) allZero

theorem triangular (hx : Function.Injective x) (hy : ∀ i, Function.Injective (y i))
    (deg : Degree d P)
    (zero : ∀ i ≤ d, ∀ j ≤ i, read d P (x i) (y i j)=0) :
    ∀ m ≤ d, P m = 0 := by
  suffices H : ∀ k ≤ d, ∀ j, d-k≤j → j≤d → P j=0 by
    exact fun m hm => H d le_rfl m (by omega) hm
  have step (m : ℕ) (hm : m≤d) (done : ∀ j, m<j → j≤d → P j=0) : P m=0 := by
    let f := fun i : Fin (d-m+1) => x (m+i.val)
    have inj : Function.Injective f := fun i j eq => Fin.ext (Nat.add_left_cancel (hx eq))
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj
    · intro i
      have u : m+i.val ≤ d := by omega
      exact row hm (Nat.le_add_right ..) (hy _) (zero _ u) done
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (deg m hm)
  intro k
  induction k with
  | zero =>
    intro _ j h u
    exact step j u (by intro i a b; omega)
  | succ k ih =>
    intro hk j h u
    exact step j u (fun i a b => ih (by omega) i (by omega) b)

/-- Row i starts at slot 0+1+...+i. Each prefix ending at a row
has exactly as many samples as a total-degree polynomial has coefficients. -/
def offset : ℕ → ℕ
  | 0 => 0
  | i+1 => offset i + (i+1)

theorem offset_count (i : ℕ) : 2 * offset i = i*(i+1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [offset,Nat.left_distrib,ih]
    ring

theorem offset_mono : StrictMono offset :=
  strictMono_nat_of_lt_succ (fun i => by rw [offset]; omega)

theorem offset_large (i : ℕ) : i ≤ offset i := offset_mono.id_le i

theorem interval (n : ℕ) : ∃ i : ℕ, offset i ≤ n ∧ n < offset (i+1) := by
  induction n with
  | zero => exact ⟨0,le_rfl,by decide⟩
  | succ n ih =>
    obtain ⟨i,h,k⟩ := ih
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt k) with t|t
    · exact ⟨i,by omega,t⟩
    exact ⟨i+1,t.ge,t.trans_lt (offset_mono (Nat.lt_succ_self _))⟩

def rowAt (n : ℕ) := Classical.choose (interval n)

theorem slot {i j : ℕ} (h : j ≤ i) : rowAt (offset i + j)=i := by
  have u : offset (rowAt (offset i + j)) ≤ offset i + j ∧
      offset i + j < offset (rowAt (offset i + j)+1) := Classical.choose_spec (interval _)
  have e := offset_mono.lt_iff_lt.mp (lt_of_le_of_lt (Nat.le_add_right ..) u.2)
  have w : offset i + j < offset (i+1) := by rw [offset]; omega
  have f := offset_mono.lt_iff_lt.mp (u.1.trans_lt w)
  omega

theorem reject {X Y : ℕ → ℝ} (hx : Function.Injective x)
    (measured : ∀ n, X n=x (rowAt n)) (hy : Function.Injective Y) (deg : Degree d P)
    (zero : ∀ n < offset (d+1), read d P (X n) (Y n)=0) :
    ∀ m ≤ d, P m = 0 := by
  apply triangular (y:=fun i j => Y (offset i+j)) hx
    (fun _ _ _ h => Nat.add_left_cancel (hy h)) deg
  intro i hi j hj
  have w : offset i + j < offset (i+1) := by rw [offset]; omega
  have e := zero (offset i+j) (w.trans_le (offset_mono.monotone (by omega)))
  rwa [measured,slot hj] at e


end PolynomialProbe
