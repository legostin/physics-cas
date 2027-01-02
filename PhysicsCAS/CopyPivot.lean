module

public import PhysicsCAS.CopyTensor
import Mathlib.Tactic.FieldSimp

/-! Inverting the trace-free square including the null and zero cases.
Every nonzero pivot produces an exact rational witness over rational complex data. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
@[expose] public section
noncomputable section
namespace CopyBound
open Matrix

def Fits (Q : Tensor) := ∃ (a : ℂ) (z : Vector3), a≠0 ∧ Q=copy a z
def root (Q : Tensor) := I₃ Q / I₂ Q
def lifted (Q : Tensor) := Q + root Q • (1 : Tensor)
def column (M : Tensor) (j : Fin 3) : Vector3 := fun i => M i j

/-- The branch where the quadratic invariant vanishes has shift zero.
Division by zero in Lean gives zero, so the same formula applies. -/
theorem recover (a : ℂ) (z : Vector3) : root (copy a z) = shift a z := by
  rw [root,second,third]
  by_cases h : shift a z=0
  · simp [h]
  field_simp

theorem lift_copy (a : ℂ) (z : Vector3) : lifted (copy a z) = a • line z := by
  rw [lifted,recover,copy,sub_add_cancel]

theorem rebuild (Q : Tensor) (a : ℂ) (z : Vector3)
    (t : Q.trace=0) (h : lifted Q=a • line z) : Q=copy a z := by
  have eq := congrArg Matrix.trace h
  rw [lifted,trace_add,trace_smul,t,zero_add,trace_smul,line_trace,trace_one] at eq
  have r : root Q = shift a z := by
    simp only [Fintype.card_fin,Nat.cast_ofNat,smul_eq_mul] at eq
    exact (eq_div_iff (by norm_num : (3:ℂ)≠0)).mpr eq
  rw [copy,←h,lifted,←r,add_sub_cancel_right]

variable {Q : Tensor}

/-- Every diagonal pivot, even a zero one, obeys these polynomial relations. -/
theorem minors (f : Fits Q) (i j k : Fin 3) :
    lifted Q i j * lifted Q k k = lifted Q i k * lifted Q j k := by
  obtain ⟨a,z,_,rfl⟩ := f
  rw [lift_copy]
  simp only [Matrix.smul_apply,smul_eq_mul,line,Matrix.of_apply]
  ring

theorem pivot {k : Fin 3} (p : lifted Q k k≠0) :
    Fits Q ↔ Q=copy (lifted Q k k)⁻¹ (column (lifted Q) k) := by
  refine ⟨fun f => ?_,fun h => ⟨_,_,inv_ne_zero p,h⟩⟩
  have tr : Q.trace=0 := by obtain ⟨a,z,_,rfl⟩ := f; exact zero_trace _ _
  apply rebuild Q _ _ tr
  ext i j : 1
  simp only [Matrix.smul_apply,smul_eq_mul,line,Matrix.of_apply,column]
  rw [←div_eq_inv_mul,eq_div_iff p]
  exact minors f i j k

theorem no_pivot (h : ∀ k, lifted Q k k=0) : Fits Q ↔ Q=0 := by
  constructor
  · rintro ⟨a,z,nz,rfl⟩
    have z0 : z=0 := by
      funext i
      have q := h i
      rw [lift_copy] at q
      simp only [Matrix.smul_apply,smul_eq_mul,line,Matrix.of_apply] at q
      exact (mul_self_eq_zero.mp ((mul_eq_zero.mp q).resolve_left nz))
    rw [z0]
    ext i j : 1
    simp [copy,line,shift,dot]
  · rintro rfl
    refine ⟨1,0,one_ne_zero,?_⟩
    ext i j : 1
    simp [copy,line,shift,dot]

theorem test : Fits Q ↔ Q.trace=0 ∧ ∀ i j k : Fin 3,
    lifted Q i j * lifted Q k k = lifted Q i k * lifted Q j k := by
  constructor
  · intro f
    refine ⟨?_,minors f⟩
    obtain ⟨a,z,_,rfl⟩ := f
    exact zero_trace _ _
  · rintro ⟨tr,h⟩
    by_cases nz : ∃ k, lifted Q k k≠0
    · obtain ⟨k,p⟩ := nz
      refine ⟨_,column (lifted Q) k,inv_ne_zero p,rebuild _ _ _ tr ?_⟩
      ext i j : 1
      simp only [Matrix.smul_apply,smul_eq_mul,line,Matrix.of_apply,column]
      rw [←div_eq_inv_mul,eq_div_iff p]
      exact h i j k
    · push Not at nz
      have zero : lifted Q=0 := by
        ext i j : 1
        have m := h i i j
        rw [nz,zero_mul,eq_comm] at m
        exact mul_self_eq_zero.mp m
      refine ⟨1,0,one_ne_zero,rebuild _ _ _ tr ?_⟩
      rw [zero]
      ext i j : 1
      simp [line]

end CopyBound
