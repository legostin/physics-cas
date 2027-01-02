module

public import PhysicsCAS.ProbeGreedy

/-! The periodic orbit of the greedy successor gives an extremal
sample-size bound. No ordering or distinctness of the input lifts
is assumed. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace PolynomialProbe.Robust.Arc
open Real Function
variable {α : Type} {A : α → ℝ} {w : ℝ} {d L : ℕ}

theorem orbit [Fintype α] [Nonempty α] (g : α → α) :
    ∃ x : α, ∃ L : ℕ, 0<L ∧ L≤Fintype.card α ∧ g^[L] x=x := by
  let n := Fintype.card α
  obtain ⟨x⟩ := ‹Nonempty α›
  let f : Fin (n+1) → α := fun i => g^[i.val] x
  obtain ⟨a,b,ne,t⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  obtain ⟨i,j,lt,same⟩ : ∃ i j : Fin (n+1), i<j ∧ f i=f j := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨a,b,h,t⟩
    exact ⟨b,a,h,t.symm⟩
  have less : i.val<j.val := lt
  refine ⟨f i,j.val-i.val,Nat.sub_pos_of_lt less,
    Nat.le_trans (Nat.sub_le ..) (Nat.le_of_lt_succ j.isLt),?_⟩
  unfold f
  rw [←iterate_add_apply,Nat.sub_add_cancel less.le]
  exact same.symm

namespace Walk
variable (G : Walk A w)

theorem lap (x : α) (period : G.go^[L] x=x) (n : ℕ) :
    G.rise x (L*n)=n*G.rise x L := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [Nat.mul_succ,add_comm (L*n),split,period,ih,Nat.cast_add,Nat.cast_one]
    ring

theorem lower (x : α) (hL : 0<L) : L*w<G.rise x L := by
  induction L,hL using Nat.le_induction generalizing x with
  | base => simpa [rise] using G.past x
  | succ n _ ih =>
    rw [Nat.cast_add,Nat.cast_one,rise]
    linarith only [G.past x,ih (G.go x)]

theorem upper (fail : ¬Covered A w d) (x : α) (hL : 0<L) :
    G.rise x (d*L) < L*π := by
  have bound (y : α) : G.rise y d<π := lt_of_not_ge fun v => fail (G.cover y d v)
  induction L,hL using Nat.le_induction generalizing x with
  | base => simpa using bound x
  | succ n _ ih =>
    rw [Nat.mul_succ,add_comm (d*n),split,Nat.cast_add,Nat.cast_one]
    linarith only [bound x,ih (G.go^[d] x)]

theorem laps (fail : ¬Covered A w d) (hw : 0≤w) (x : α) (hL : 0<L)
    (period : G.go^[L] x=x) : ∃ q : ℕ, 0<q ∧ d*q<L ∧ L*w<q*π := by
  obtain ⟨m,u⟩ := G.floors x L
  rw [period,sub_self,zero_add] at u
  have a := G.lower x hL
  have b := G.upper fail x hL
  rw [mul_comm d,G.lap x period,u,←mul_assoc] at b
  rw [u] at a
  have pos : (0:ℝ)<m := pos_of_mul_pos_left
    (lt_of_le_of_lt (by positivity : (0:ℝ)≤L*w) a) pi_pos.le
  have hp : 0<m := by exact_mod_cast pos
  have lt : (d:ℤ)*m<L := by exact_mod_cast (lt_of_mul_lt_mul_right b pi_pos.le)
  refine ⟨m.toNat,by omega,?_,?_⟩
  · have e : (d:ℤ)*(m.toNat:ℤ)<L := by rwa [Int.toNat_of_nonneg hp.le]
    exact_mod_cast e
  rwa [←Int.cast_natCast m.toNat,Int.toNat_of_nonneg hp.le]

end Walk

/-- For at most n samples, non-coverage needs an integer number of laps
q with d*q+1≤n. The uniform grid with that many points suffices. -/
theorem obstruction [Fintype α] [Nonempty α] (hw : 0≤w) (fail : ¬Covered A w d) :
    ∃ q : ℕ, 0<q ∧ d*q+1≤Fintype.card α ∧ w<q*sector (d*q+1) := by
  obtain ⟨G⟩ := greedy A w
  obtain ⟨x,L,hL,b,per⟩ := orbit G.go
  obtain ⟨q,hq,lt,u⟩ := G.laps fail hw x hL per
  refine ⟨q,hq,(show d*q+1≤L from lt).trans b,?_⟩
  unfold sector
  rw [←mul_div_assoc,lt_div_iff₀ (by positivity),mul_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show d*q+1≤L from lt)) hw) u

end PolynomialProbe.Robust.Arc
