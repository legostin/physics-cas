module

public import PhysicsCAS.CrossBase
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross.Separate

variable {K : Type*} [Field K] [CharZero K]

/-! Injectivity of univariate evaluation over the field of
constants of a derivation. Designed for small, generated coefficient
tables without a separate encoding into a polynomial ring. -/

def val (x : K) : List K → K
  | [] => 0
  | a::t => a+x*val x t

def scaleFrom (i : ℕ) : List K → List K
  | [] => []
  | a::t => i*a::scaleFrom (i+1) t

def frozen (D : Op K) (t : List K) := ∀ a ∈ t, D a=0

variable {D : Op K} {x : K} {t : List K}

omit [CharZero K] in
theorem scale_len (t : List K) (i : ℕ) : (scaleFrom i t).length=t.length := by
  induction t generalizing i with
  | nil => rfl
  | cons a t ih => simp only [scaleFrom,List.length_cons,ih]

theorem frozen.scale (h : frozen D t) (i : ℕ) : frozen D (scaleFrom i t) := by
  induction t generalizing i with
  | nil => simp [frozen,scaleFrom]
  | cons a t ih =>
    simp only [frozen,List.forall_mem_cons] at h
    rw [scaleFrom,frozen,List.forall_mem_cons]
    exact ⟨by rw [dprod,D.map_natCast,h.1];ring,ih h.2 _⟩

theorem scale_zero (t : List K) (i : ℕ) (n : 0<i)
    (z : ∀ a ∈ scaleFrom i t, a=0) : ∀ a ∈ t, a=0 := by
  induction t generalizing i with
  | nil => simp
  | cons a t ih =>
    rw [scaleFrom,List.forall_mem_cons] at z
    rw [List.forall_mem_cons]
    exact ⟨(mul_eq_zero.mp z.1).resolve_left (Nat.cast_ne_zero.mpr n.ne'),
      ih (i+1) (by omega) z.2⟩

theorem derivative_formula (D : Op K) (x : K) (i : ℕ) (h : frozen D t) :
    D x*val x (scaleFrom i t)=i*D x*val x t+x*D (val x t) := by
  induction t generalizing i with
  | nil => simp [scaleFrom,val]
  | cons a t ih =>
    rw [frozen,List.forall_mem_cons] at h
    rw [scaleFrom,val,val,map_add,dprod,h.1]
    have u := ih (i+1) h.2
    rw [Nat.cast_add,Nat.cast_one] at u
    linear_combination x*u

omit [CharZero K] in
theorem val_zero (x : K) (h : ∀ a ∈ t, a=0) : val x t=0 := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [List.forall_mem_cons] at h
    rw [val,h.1,ih h.2,mul_zero,add_zero]

theorem val_iff (n : D x≠0) (c : frozen D t) : val x t=0 ↔ ∀ a ∈ t, a=0 := by
  refine ⟨fun z => ?_,val_zero x⟩
  generalize h : t.length=m
  induction m generalizing t with
  | zero =>
    have p := List.length_eq_zero_iff.mp h
    simp [p]
  | succ m ih =>
    cases t with
    | nil => simp
    | cons a t =>
      rw [List.length_cons,Nat.succ.injEq] at h
      rw [frozen,List.forall_mem_cons] at c
      have p : val x (scaleFrom 1 t)=0 := by
        have k := congrArg D z
        rw [val,map_add,dprod,c.1,map_zero] at k
        have y := derivative_formula D x 1 (t:=t) c.2
        rw [Nat.cast_one] at y
        apply mul_left_cancel₀ n
        rw [mul_zero]
        linear_combination y+k
      have s := ih (t:=scaleFrom 1 t) (frozen.scale (t:=t) c.2 1) p ((scale_len _ _).trans h)
      have u := scale_zero t 1 (by decide) s
      rw [val,val_zero x u,mul_zero,add_zero] at z
      exact List.forall_mem_cons.mpr ⟨z,u⟩

end Cross.Separate
