module

public import PhysicsCAS.ProbeAlias
public import Mathlib.Data.Fintype.Pigeonhole

/-! Greedy covering on a circle of length π. Angles are arbitrary real
lifts. A forward step stops at the first sample strictly past a closed
interval of width w. This includes the possibility of coming back to
the starting point on the next lap. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace PolynomialProbe.Robust.Arc
open Set Real Function

variable {α : Type} {A : α → ℝ} {w : ℝ}

def Covered (A : α → ℝ) (w : ℝ) (d : ℕ) :=
  ∃ b : Fin d → ℝ, ∀ x, ∃ i : Fin d, ∃ n : ℤ, A x+n*π ∈ Icc (b i) (b i+w)

structure Walk (A : α → ℝ) (w : ℝ) where
  go : α → α
  step : α → ℝ
  turn : α → ℤ
  eq : ∀ x, step x=A (go x)-A x+turn x*π
  past : ∀ x, w<step x
  least : ∀ x y, ∀ m : ℤ, w<A y-A x+m*π → step x≤A y-A x+m*π

theorem greedy [Fintype α] [Nonempty α] (A : α → ℝ) (w : ℝ) :
    Nonempty (Walk A w) := by
  let u := fun x y => (w-(A y-A x))/π
  let k := fun x y => ⌊u x y⌋+1
  let step := fun x y => A y-A x+ (k x y:ℝ)*π
  choose g _ best using (fun x => Finset.exists_min_image Finset.univ (step x)
    Finset.univ_nonempty)
  refine ⟨g,fun x => step x (g x),fun x => k x (g x),fun x => rfl,?_,?_⟩
  · intro x
    have e := (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one (u x (g x)))
    unfold step k
    push_cast
    linarith only [e]
  intro x y m h
  have e : ⌊u x y⌋<m := Int.floor_lt.mpr ((div_lt_iff₀ pi_pos).mpr (by linarith only [h]))
  apply (best x y (Finset.mem_univ _)).trans
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show k x y ≤ m from e)) pi_pos.le) _

namespace Walk
variable (G : Walk A w)

def rise (x : α) : ℕ → ℝ
  | 0 => 0
  | n+1 => G.step x + rise (G.go x) n

theorem split (x : α) (m n : ℕ) :
    G.rise x (m+n) = G.rise x m + G.rise (G.go^[m] x) n := by
  induction m generalizing x with
  | zero => simp [rise]
  | succ m ih =>
    rw [Nat.succ_add,rise,rise,iterate_succ_apply,ih,add_assoc]

theorem floors (x : α) (n : ℕ) :
    ∃ m : ℤ, G.rise x n=A (G.go^[n] x)-A x+m*π := by
  induction n generalizing x with
  | zero => exact ⟨0,by simp [rise]⟩
  | succ n ih =>
    obtain ⟨m,e⟩ := ih (G.go x)
    refine ⟨G.turn x+m,?_⟩
    rw [rise,e,G.eq,iterate_succ_apply,Int.cast_add]
    ring

/-- The first d arcs cover every sample lift that is passed before step d. -/
theorem partialCover (x : α) (d : ℕ) :
    ∃ b : Fin d → ℝ, ∀ y : α, ∀ m : ℤ, A y+m*π∈Ico (A x) (A x+G.rise x d) →
      ∃ i : Fin d, ∃ n : ℤ, A y+n*π∈Icc (b i) (b i+w) := by
  induction d generalizing x with
  | zero => exact ⟨Fin.elim0,by simp [rise]⟩
  | succ d ih =>
    obtain ⟨b,inside⟩ := ih (G.go x)
    refine ⟨Fin.cons (A x) b,?_⟩
    rintro y m ⟨lo,hi⟩
    rcases le_or_gt (A y+m*π) (A x+w) with v|v
    · exact ⟨0,m,by rw [Fin.cons_zero]; exact ⟨lo,v⟩⟩
    have l := G.least x y m (by linarith only [v])
    rw [rise,G.eq] at hi
    rw [G.eq] at l
    obtain ⟨i,n,t⟩ := inside y (m-G.turn x) (by
      rw [Int.cast_sub]
      constructor <;> linarith only [l,hi])
    exact ⟨i.succ,n,by rw [Fin.cons_succ]; exact t⟩

theorem cover (x : α) (d : ℕ) (wide : π≤G.rise x d) : Covered A w d := by
  obtain ⟨b,cover⟩ := G.partialCover x d
  refine ⟨b,fun y => ?_⟩
  let u := (A y-A x)/π
  have lo := (le_div_iff₀ pi_pos).mp (Int.floor_le u)
  have hi := (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one u)
  apply cover y (-⌊u⌋)
  rw [Int.cast_neg]
  constructor <;> linarith only [wide,lo,hi]

end Walk
end PolynomialProbe.Robust.Arc
