module

public import PhysicsCAS.SeparateHorner
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross.Separate

variable {K : Type*} [Field K] [CharZero K]

/-! A nonzero Jacobian implies that the two latent coordinates
are independent over the common constants. -/

def grid (z t : K) (coeff : List (List K)) := val z (coeff.map (val t))

def still (D E : Op K) (coeff : List (List K)) :=
  ∀ row ∈ coeff, frozen D row ∧ frozen E row

def cancel (D E : Op K) (t : K) : Op K := E t • D - D t • E

variable {D E : Op K} {z t : K} {row : List K}

theorem cancel_apply (D E : Op K) (t x : K) :
    cancel D E t x=E t*D x-D t*E x := by
  simp [cancel]

theorem frozen.combine (h : frozen D row) (e : frozen E row) (t : K) :
    frozen (cancel D E t) row := by
  intro a i
  rw [cancel_apply,h a i,e a i,mul_zero,mul_zero,sub_zero]

theorem constant_val (h : frozen D row) (a : D t=0) : D (val t row)=0 := by
  induction row with
  | nil => simp [val]
  | cons x row ih =>
    rw [frozen,List.forall_mem_cons] at h
    rw [val,map_add,dprod,h.1,a,ih h.2]
    ring

theorem grid_iff (n : D z*E t-D t*E z≠0) (coeff : List (List K)) (h : still D E coeff) :
    grid z t coeff=0 ↔ ∀ r ∈ coeff, ∀ a ∈ r, a=0 := by
  have left : cancel D E t z≠0 := by rw [cancel_apply,mul_comm (E t)]; exact n
  have right : cancel E D z t≠0 := by rw [cancel_apply,mul_comm (E z)]; exact n
  have s : cancel D E t t=0 := by rw [cancel_apply,mul_comm,sub_self]
  have g : frozen (cancel D E t) (coeff.map (val t)) := by
    intro a i
    obtain ⟨r,k,rfl⟩ := List.mem_map.mp i
    exact constant_val ((h r k).1.combine (h r k).2 t) s
  rw [grid,val_iff left g]
  constructor
  · intro i r k
    exact (val_iff right ((h r k).2.combine (h r k).1 z)).mp (i _ (List.mem_map_of_mem k))
  intro i a j
  obtain ⟨r,k,rfl⟩ := List.mem_map.mp j
  exact val_zero _ (i r k)

end Cross.Separate
