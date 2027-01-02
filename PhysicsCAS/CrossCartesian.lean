module

public import PhysicsCAS.CrossDyad
public import PhysicsCAS.Crossing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! One theorem exposing the complete coordinate dictionary. -/

theorem dictionary (F : Frame K) (i : K) (f : Fixed F i) (j : i^2= -1) :
    (∀ V : Vec K, vector i (decode i V)=V) ∧
    (∀ A, decode i (vector i A)=A) ∧
    (∀ T, stf T → tensor i (pack i T)=T) ∧
    (∀ Q, stf (tensor i Q) ∧ pack i (tensor i Q)=Q) ∧
    (∀ A B, tensor i (product A B)=traceFree (vector i A) (vector i B)) ∧
    (∀ A, EM F i (vector i A) ↔ Maxwell F A) ∧
    (∀ Q, Columns F i (tensor i Q) ↔ Free F Q) ∧
    (∀ T, stf T → Columns F i T → Planar F (pack i T) →
      F.u (pack i T).p ≠ 0 → F.v (pack i T).q ≠ 0 →
      (Pair F (pack i T) ↔ Pure (pack i T) ∧ Roots F (pack i T)) ∧
      (HasRoots K → (Pair F (pack i T) ↔ Pure (pack i T)) ∧
        (UnitPair F (pack i T) ↔ Pure (pack i T)) ∧ Triple F (pack i T))) := by
  refine ⟨vector_decode j,decode_vector j,tensor_pack j,fun Q =>
    ⟨tensor_stf i Q,pack_tensor j Q⟩,tensor_product j,em_iff f j,columns_iff f j,?_⟩
  intro T s e p u v
  have a := (columns_iff f j (pack i T)).mp (by rw [tensor_pack j T s];exact e)
  have g := (travel_iff F _).mpr ⟨p,a,u,v⟩
  exact ⟨pair_iff g f j,after_roots g⟩

end Cross
