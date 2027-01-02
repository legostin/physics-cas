module

public import PhysicsCAS.BeamStep

/-! Exact possible and guaranteed rates for independent intervals of two edge contributions and a positive bulk contribution. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse
namespace Edge

namespace Schedule

structure Bounds where
  p₀ : ℝ
  p₁ : ℝ
  q₀ : ℝ
  q₁ : ℝ
  r₀ : ℝ
  r₁ : ℝ

variable {B : Bounds} {n p q r t u : ℝ} {s : Bool} {j : ℕ}

def Good (B : Bounds) := B.p₀≤B.p₁ ∧ B.q₀≤B.q₁ ∧ 0<B.r₀ ∧ B.r₀≤B.r₁

def Sample (B : Bounds) (p q r : ℝ) :=
  p ∈ Icc B.p₀ B.p₁ ∧ q ∈ Icc B.q₀ B.q₁ ∧ r ∈ Icc B.r₀ B.r₁

def Pass (s : Bool) (t n : ℝ) := if s then t<n else t≤n

def Reaches (s : Bool) (n p q r : ℝ) := Pass s (2*(p-q)) ((n-2)*r)

def Possible (B : Bounds) (s : Bool) (n : ℝ) :=
  ∃ p q r, Sample B p q r ∧ Reaches s n p q r

def Guaranteed (B : Bounds) (s : Bool) (n : ℝ) :=
  ∀ p q r, Sample B p q r → Reaches s n p q r

def easy (B : Bounds) := 2+2*(B.p₀-B.q₁)/B.r₁
def hard (B : Bounds) := 2+2*(B.p₁-B.q₀)/B.r₀

theorem levers {a b c : ℝ} (hn : 2≤n) (u : a≤p) (v : q≤b) (w : r≤c)
    (m : Reaches s n p q r) : Reaches s n a b c := by
  have j := mul_le_mul_of_nonneg_left w (sub_nonneg.mpr hn)
  cases s <;> simp [Reaches,Pass] at m ⊢ <;> linarith

theorem offset (hr : 0<r) :
    Reaches s n p q r ↔ Pass s (2+2*(p-q)/r) n := by
  cases s
  · simp only [Reaches,Pass,Bool.false_eq_true,ite_false]
    rw [add_comm (2:ℝ),←le_sub_iff_add_le,div_le_iff₀ hr]
  simp only [Reaches,Pass,ite_true]
  rw [add_comm (2:ℝ),←lt_sub_iff_add_lt,div_lt_iff₀ hr]

theorem possible (g : Good B) (h : 2≤n) :
    Possible B s n ↔ Pass s (easy B) n := by
  rw [easy,←offset (g.2.2.1.trans_le g.2.2.2)]
  constructor
  · rintro ⟨_,_,_,⟨z,y,w⟩,v⟩
    exact levers h z.1 y.2 w.2 v
  intro v
  exact ⟨_,_,_,⟨left_mem_Icc.mpr g.1,right_mem_Icc.mpr g.2.1,
    right_mem_Icc.mpr g.2.2.2⟩,v⟩

theorem guaranteed (g : Good B) (h : 2≤n) :
    Guaranteed B s n ↔ Pass s (hard B) n := by
  rw [hard,←offset g.2.2.1]
  constructor
  · intro k
    exact k _ _ _ ⟨right_mem_Icc.mpr g.1,left_mem_Icc.mpr g.2.1,left_mem_Icc.mpr g.2.2.2⟩
  rintro v _ _ _ ⟨z,y,w⟩
  exact levers h z.2 y.1 w.1 v

def First (f : ℝ → Prop) (k : ℕ) :=
  2≤k ∧ f k ∧ ∀ i : ℕ, 2 ≤ i → f i → k ≤ i

theorem first (f : ℝ → Prop) (e : ∀ n : ℝ, 2≤n → (f n ↔ Pass s t n))
    (l : 2≤j) (r : Pass s t j) (k : j=2 ∨ ¬ Pass s t ((j:ℝ)-1)) :
    First f j := by
  refine ⟨l,(e j (by exact_mod_cast l)).mpr r,?_⟩
  intro i u v
  rcases k with rfl|k
  · exact u
  by_contra! a
  have q : (i:ℝ)+1≤(j:ℝ) := by exact_mod_cast (show i+1≤j from a)
  have p := (e i (by exact_mod_cast u)).mp v
  exact k (by cases s <;> simp [Pass] at p ⊢ <;> linarith)

end Schedule

end Edge
end Beam
