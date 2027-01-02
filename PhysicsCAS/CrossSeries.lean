module

public import PhysicsCAS.CrossRigid
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! Binary forms of arbitrary positive degree. We store coefficients
in order of increasing powers of Y, without binomial weights.
Plane translation invariance is required on EACH factor here. -/

namespace Series
open Finset
abbrev Coeff (K : Type*) := ℕ → K

def conv (A B : Coeff K) (k : ℕ) := ∑ j ∈ range (k+1), A j * B (k-j)

structure Beam (F : Frame K) (r : ℕ) (A : Coeff K) : Prop where
  bound : ∀ k, r<k → A k=0
  start : ∀ k, k≠0 → F.u (A k)=0
  last : ∀ k, k≠r → F.v (A k)=0
  left : ∀ k, F.l (A k)=0
  right : ∀ k, F.r (A k)=0

structure Moving (F : Frame K) (r : ℕ) (A : Coeff K) : Prop extends Beam F r A where
  p : F.u (A 0)≠0
  q : F.v (A r)≠0

structure Represents (Q A B : Coeff K) (s : K) : Prop where
  nz : s≠0
  match_at : ∀ j, conv A B j=s*Q j

variable {F : Frame K} {r t : ℕ} {A B Q : Coeff K} {s : K}

omit [CharZero K] in
theorem conv_comm (A B : Coeff K) (k : ℕ) : conv A B k=conv B A k := by
  rw [conv,conv,←sum_range_reflect (fun j => A j*B (k-j))]
  apply sum_congr rfl
  intro i h
  rw [mem_range] at h
  rw [show k+1-1-i=k-i by omega,show k-(k-i)=i by omega,mul_comm]

omit [CharZero K] in
theorem Represents.flip (h : Represents Q A B s) : Represents Q B A s :=
  ⟨h.nz,fun j => (conv_comm B A j).trans (h.match_at j)⟩

omit [CharZero K] in
theorem Represents.leading (h : Represents Q A B s) : A 0*B 0=s*Q 0 := by
  simpa [conv] using h.match_at 0

theorem Represents.trailing (h : Represents Q A B s) (a : Beam F r A) (b : Beam F t B) :
    A r*B t=s*Q (r+t) := by
  rw [←h.match_at,conv,sum_eq_single_of_mem r (mem_range.mpr (by omega))]
  · rw [Nat.add_sub_cancel_left]
  intro k _ e
  rcases lt_or_gt_of_ne e with j|j
  · rw [b.bound _ (by omega),mul_zero]
  rw [a.bound _ j,zero_mul]

theorem dconv (D : Op K) (A B : Coeff K) (k : ℕ) :
    D (conv A B k)=conv (D ∘ A) B k+conv (D ∘ B) A k := by
  rw [conv_comm (D ∘ B) A k]
  simp only [conv,map_sum,dprod,sum_add_distrib,Function.comp_apply]

omit [CharZero K] in
theorem impulse (g : ∀ k, k≠r → A k=0) (B : Coeff K) (j : ℕ) :
    conv A B (r+j)=A r*B j := by
  rw [conv,sum_eq_single_of_mem r (mem_range.mpr (by omega)),Nat.add_sub_cancel_left]
  exact fun i _ h => by rw [g i h,zero_mul]

theorem front (a : Beam F r A) (b : Beam F t B) (j : ℕ) :
    F.u (conv A B j)=F.u (A 0)*B j+F.u (B 0)*A j := by
  rw [dconv]
  have x := impulse (A:=F.u ∘ A) a.start B j
  have y := impulse (A:=F.u ∘ B) b.start A j
  rw [zero_add] at x y
  rw [x,y]
  rfl

theorem back (a : Beam F r A) (b : Beam F r B) (j : ℕ) :
    F.v (conv A B (r+j))=F.v (A r)*B j+F.v (B r)*A j := by
  rw [dconv,impulse (A:=F.v ∘ A) a.last,impulse (A:=F.v ∘ B) b.last]
  rfl

end Series

end Cross
