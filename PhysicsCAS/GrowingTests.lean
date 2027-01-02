module

public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! A finite but growing family of tests, with no monotonicity assumption on the tests. -/
@[expose] public section
noncomputable section

namespace GrowingTests
open Filter Classical

variable {X : Type*} {l : Filter X} {B : X → ℕ} {P : ℕ → X → Prop}

/-- A prescribed budget only bounds the search. It need not itself work as a test level.
The result is the largest initial segment passing at this point (zero also encodes failure
of the first test; that ambiguity disappears eventually). -/
def depth (P : ℕ → X → Prop) (B : X → ℕ) (x : X) :=
  Nat.findGreatest (fun n => ∀ k≤n, P k x) (B x)

theorem bounded (P : ℕ → X → Prop) (B : X → ℕ) (x : X) : depth P B x≤B x := by
  unfold depth
  exact Nat.findGreatest_le _

theorem fixed (h : ∀ k, ∀ᶠ x in l, P k x) (n : ℕ) :
    ∀ᶠ x in l, ∀ k≤n, P k x := by
  induction n with
  | zero => exact (h 0).mono fun x hx k hk => (Nat.eq_zero_of_le_zero hk).symm ▸ hx
  | succ n ih =>
    refine (ih.and (h (n+1))).mono ?_
    intro x hx k hk
    rcases hk.eq_or_lt with rfl|p
    · exact hx.2
    exact hx.1 k (Nat.le_of_lt_succ p)

theorem grows (h : ∀ k, ∀ᶠ x in l, P k x) (g : Tendsto B l atTop) :
    Tendsto (depth P B) l atTop := by
  apply tendsto_atTop.mpr
  intro n
  refine ((tendsto_atTop.mp g n).and (fixed h n)).mono ?_
  intro x hx
  unfold depth
  exact Nat.le_findGreatest hx.1 hx.2

theorem valid (h : ∀ k, ∀ᶠ x in l, P k x) (B : X → ℕ) :
    ∀ᶠ x in l, ∀ k≤depth P B x, P k x := by
  refine (fixed h 0).mono ?_
  intro x hx
  unfold depth
  exact Nat.findGreatest_spec (P:=fun n => ∀ k≤n, P k x) (Nat.zero_le (B x)) hx

theorem select (h : ∀ k, ∀ᶠ x in l, P k x) (g : Tendsto B l atTop) :
    ∃ R : X → ℕ, Tendsto R l atTop ∧ (∀ x, R x≤B x) ∧
      ∀ᶠ x in l, ∀ k≤R x, P k x :=
  ⟨depth P B,grows h g,bounded P B,valid h B⟩

/-- No prescribed diverging schedule follows from the fixed-test quantifiers alone. -/
theorem obstruction (g : Tendsto B l atTop) :
    ∃ Q : ℕ → X → Prop, (∀ k, ∀ᶠ x in l, Q k x) ∧ ∀ x, ¬Q (B x) x :=
  ⟨fun k x => k<B x,fun k => tendsto_atTop.mp g (k+1),fun _ => lt_irrefl _⟩

end GrowingTests
