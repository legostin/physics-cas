module

public import PhysicsCAS.BoxTail

/-! Outward bounds without imported numerical data at the three possible
dimensions of a proper face in the four-axis example. -/
@[expose] public section
noncomputable section
namespace FourCube
open Real Finset Filter Topology MellinBox RadialSeries Rectangular BoxTail
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def subtotal (k : ℕ) : ℚ :=
  ∑ a : Fin k → Mode 2, (1 / ∑ i, (((a i).1.val:ℚ)+1)^2)^4

theorem exact_head (k : ℕ) : B k 2 = (subtotal k : ℝ) := by
  unfold B box series subtotal
  rw [Rat.cast_sum]
  apply sum_congr rfl
  intro a _
  simp only [level,freq,exp_zero,mul_one]
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,rpow_natCast]
  push_cast
  rfl

theorem head1 : subtotal 1 = 257/128 := by decide +kernel
theorem head2 : subtotal 2 = 168817/640000 := by decide +kernel
theorem head3 : subtotal 3 = 8491/69984 := by decide +kernel

def block (k : ℕ) := total (fun _ : Fin k => 0) 4

theorem blocks :
    block 1 < 201/100 ∧ block 2 < 273/1000 ∧ block 3 < 171/1000 := by
  have a := BoxTail.bound (k:=1) le_rfl (by decide)
  have b := BoxTail.bound (k:=2) (by decide) (by decide)
  have c := BoxTail.bound (k:=3) (by decide) le_rfl
  rw [exact_head,head1] at a
  rw [exact_head,head2] at b
  rw [exact_head,head3] at c
  unfold block
  refine ⟨lt_of_le_of_lt a ?_,lt_of_le_of_lt b ?_,lt_of_le_of_lt c ?_⟩ <;>
    norm_num [factor]

theorem cubes : C 1 4 < 202/100 ∧ C 2 4 < 452/100 ∧ C 3 4 < 702/100 := by
  have f1 : Icc 1 (1:ℕ) = {1} := by decide
  have f2 : Icc 1 (2:ℕ) = {1,2} := by decide
  have f3 : Icc 1 (3:ℕ) = {1,2,3} := by decide
  obtain ⟨a,b,c⟩ := blocks
  unfold block at *
  unfold C
  rw [f1,f2,f3]
  norm_num [Nat.choose]
  constructor
  · linarith
  constructor <;> linarith

end FourCube
