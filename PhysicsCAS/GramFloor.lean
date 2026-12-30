module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Small checkable witnesses of a Hessian floor. Quantize the Hessian
at the centre, and submit *any* integer Gram factor approximating its
excess over a diagonal shift. No trust in a numerical factorisation. -/

@[expose] public section
namespace GramFloor
open Finset
set_option maxHeartbeats 1800000

def isum : {n : ℕ} → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => f 0 + isum (fun i : Fin n => f i.succ)

variable {n : ℕ}

theorem sum_eq (f : Fin n → ℤ) : isum f = ∑ i, f i := by
  induction n with
  | zero => simp [isum]
  | succ n ih => rw [isum,ih,Fin.sum_univ_succ]

abbrev Square (n : ℕ) (K : Type) := Fin n → Fin n → K

def remainder (A B : Square n ℤ) (d : ℤ) (i j : Fin n) : ℤ :=
  A i j - (if i=j then d else 0) - isum (fun k => B i k * B j k)

noncomputable def form (A : Square n ℝ) (x : Fin n → ℝ) :=
  ∑ i, ∑ j, A i j * x i * x j

theorem gram (B : Square n ℝ) (x : Fin n → ℝ) :
    0 ≤ form (fun i j => ∑ k, B i k * B j k) x := by
  have h : form (fun i j => ∑ k, B i k * B j k) x =
      ∑ k, (∑ i, B i k * x i)^2 := by
    unfold form
    simp_rw [sq,sum_mul,mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intros
    ring
  rw [h]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem small {A : Square n ℝ} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i j, |A i j| ≤ e) (x : Fin n → ℝ) :
    |form A x| ≤ e*n*(∑ i, (x i)^2) := by
  have p := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ)) (fun i => |x i|)
  simp only [one_mul,one_pow,sq_abs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at p
  calc
    _ ≤ ∑ i, ∑ j, |A i j * x i * x j| := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intros
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, e * |x i| * |x j| := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h i j)
        (abs_nonneg _)) (abs_nonneg _)
    _ = e*(∑ i, |x i|)^2 := by
      rw [sq, ← mul_assoc]
      conv_rhs => lhs; rw [mul_sum]
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left p he

theorem floor (H B : Square n ℝ) {d e : ℝ} (he : 0 ≤ e)
    (h : ∀ i j, |H i j - (if i=j then d else 0) - (∑ k, B i k * B j k)| ≤ e)
    (x : Fin n → ℝ) :
    (d - e*n) * (∑ i, (x i)^2) ≤ form H x := by
  have s := (abs_le.mp (small he h x)).1
  have diag : form (fun i j => if i=j then d else 0) x = d * (∑ i, (x i)^2) := by
    simp [form,ite_mul,mul_sum,sq,mul_assoc]
  have g := gram B x
  unfold form at *
  simp only [sub_mul,sum_sub_distrib] at s
  linarith

/-- H is in any positive units, the same as those of A. In the generated
certificates H is the physical Hessian times the square of the grid. -/
theorem integer (H : Square n ℝ) (A B : Square n ℤ) (d k : ℤ)
    (hk : 0 ≤ k) (check : ∀ i j, -k ≤ remainder A B d i j ∧ remainder A B d i j ≤ k)
    (close : ∀ i j, |H i j - (A i j:ℝ)| ≤ 1) (x : Fin n → ℝ) :
    ((d:ℝ) - (1+k)*n) * (∑ i, (x i)^2) ≤ form H x := by
  refine floor H (fun i j => B i j) (by positivity) ?_ x
  intro i j
  have c := check i j
  have h : |(remainder A B d i j : ℝ)| ≤ (k:ℝ) := by
    rw [abs_le]
    exact_mod_cast c
  have s : |H i j - (A i j:ℝ) + (remainder A B d i j : ℝ)| ≤ 1+k :=
    (abs_add_le _ _).trans (add_le_add (close i j) h)
  simp only [remainder, sum_eq,Int.cast_sub,Int.cast_sum,Int.cast_mul,apply_ite,
    Int.cast_zero] at s
  convert s using 2
  by_cases hh : i=j <;> simp only [hh, ↓reduceIte] <;> ring

end GramFloor
