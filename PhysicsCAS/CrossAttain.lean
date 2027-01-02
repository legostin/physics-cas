module

public import PhysicsCAS.CrossStride
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

namespace Series
open Finset

/-! Sharpness at one event. Each admitted index occurs for some
affine planar packet profiles. The constant and derivative coefficients
at the event are independent data. -/

def Survives (K : Type*) [Field K] (r h j : ℕ) :=
  ∃ A B : Coeff K, ∃ p q v w, Point r h A B p q v w ∧ conv A B j ≠ 0

variable {r h j : ℕ} {A B : Coeff K} {p q v w : K}

omit [CharZero K] in
theorem low (K : Type*) [Field K] (t : 0<r) (k : j=h ∨ j=r+h) :
    Survives K r h j := by
  let A : Coeff K := fun i => if i=0 then 1 else 0
  let B : Coeff K := fun i => if i=h ∨ i=r+h then 1 else 0
  refine ⟨A,B,0,1,1,-1,?_,?_⟩
  · constructor
    · intro i x
      simp [A, show i≠0 by omega]
    · intro i x
      simp [B, show i≠h by omega, show i≠r+h by omega]
    · simp [A]
    · simp [A,B,t.ne']
    · intro i n
      simp [A,n]
    intro i n
    by_cases z : i=h
    · subst i
      simp [A,B,shift]
    simp [B,z,n,shift,A]
    omega
  have u : ∀ i, i≠0 → A i=0 := fun i n => by simp [A,n]
  have f := impulse u B j
  rw [zero_add] at f
  rw [f]
  simp [A,B,k]

omit [CharZero K] in
theorem high (K : Type*) [Field K] (t : 0<r) (k : j=r ∨ j=r+r) :
    Survives K r h j := by
  let A : Coeff K := fun i => if i=r then 1 else 0
  let B : Coeff K := fun i => if i=0 ∨ i=r then 1 else 0
  refine ⟨A,B,1,-1,0,1,?_,?_⟩
  · constructor
    · intro i x
      simp [A,show i≠r by omega]
    · intro i x
      simp [B,show i≠0 by omega,show i≠r by omega]
    · simp [A,B,t.ne]
    · simp [A]
    · intro i n
      simp [A,B,n]
      split <;> simp
    intro i x
    simp [shift,A,show i-h ≠ r by omega]
  have u : ∀ i, i≠r → A i=0 := fun i n => by simp [A,n]
  rcases k with rfl|rfl
  · have f := impulse u B 0
    rw [add_zero] at f
    rw [f]
    simp [A,B]
  rw [impulse u B r]
  simp [A,B]

def path (K : Type*) [Field K] (r h : ℕ) : Coeff K :=
  fun i => if h ∣ i ∧ i ≤ r then 1 else 0

def tailPath (K : Type*) [Field K] (r h : ℕ) : Coeff K :=
  fun i => if h ∣ i ∧ i ≤ r ∧ 0 < i then 1 else 0

omit [CharZero K] in
theorem path_point (K : Type*) [Field K] (t : 0<r) (g : 0<h) (d : h ∣ r) :
    Point r h (path K r h) (tailPath K r h) 1 (-1) 1 (-1) := by
  constructor
  · intro i x
    simp [path,not_le.mpr x]
  · intro i x
    simp [tailPath, show ¬i≤r by omega]
  · simp [path,tailPath]
  · simp [path,tailPath,d,t,show ¬r+h≤r by omega]
  · intro i n
    simp [path,tailPath,Nat.pos_of_ne_zero n]
    split <;> simp
  intro i n
  have e : tailPath K r h i = shift h (path K r h) i := by
    unfold shift
    split
    next x =>
      have u : h ∣ i ↔ h ∣ (i-h) := by
        refine ⟨fun l => Nat.dvd_sub l (dvd_refl _),fun l => ?_⟩
        simpa [Nat.sub_add_cancel x] using dvd_add l (dvd_refl h)
      by_cases k : h ∣ i
      · have s : i≤r ↔ i-h≤r := by
          refine ⟨fun z => by omega, fun z => ?_⟩
          by_contra! b
          have y := Nat.le_of_dvd (show 0<i-r by omega) (Nat.dvd_sub k d)
          omega
        simp [tailPath,path,k,u.mp k,show 0<i by omega,s]
      simp [tailPath,path,k,mt u.mpr k]
    next x =>
      have a : ¬(h ∣ i ∧ i≤r ∧ 0<i) :=
        fun z => x (Nat.le_of_dvd z.2.2 z.1)
      simp [tailPath,a]
  rw [e]
  ring

theorem path_reaches (K : Type*) [Field K] [CharZero K] (t : 0<r) (g : 0<h)
    (d : h ∣ r) (l : h ∣ j) (m : h ≤ j) (u : j ≤ r+r) :
    Survives K r h j := by
  refine ⟨_,_,_,_,_,_,path_point K t g d,?_⟩
  let good (i : ℕ) := (h ∣ i ∧ i≤r) ∧ (h ∣ (j-i) ∧ j-i≤r ∧ 0<j-i)
  have i : ∃ i ∈ range (j+1), good i := by
    by_cases a : j≤r
    · exact ⟨0,mem_range.mpr (by omega),⟨dvd_zero _,Nat.zero_le _⟩,l,a,by omega⟩
    exact ⟨j-r,mem_range.mpr (by omega),⟨Nat.dvd_sub l d,by omega⟩,
      by rw [show j-(j-r)=r by omega];exact d,by omega,by omega⟩
  classical
  have f : conv (path K r h) (tailPath K r h) j =
      ∑ i ∈ range (j+1), if good i then (1:K) else 0 := by
    apply sum_congr rfl
    intro k _
    unfold path tailPath good
    split_ifs <;> simp_all only [and_self, not_true_eq_false,mul_one,mul_zero]
  rw [f,sum_boole,Nat.cast_ne_zero]
  exact (card_pos.mpr (by obtain ⟨a,b,c⟩ := i;exact ⟨a,mem_filter.mpr ⟨b,c⟩⟩)).ne'

end Series

end Cross
