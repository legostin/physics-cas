module

public import PhysicsCAS.FaceCriterion

/-! Bounds on the exact shell added by increasing a symmetric frequency box.
All constants for the counterexample in four dimensions are checked here. -/
@[expose] public section
noncomputable section
namespace BoxTail
open Real Finset Filter Topology MellinBox RadialSeries Rectangular
set_option maxHeartbeats 3000000

def B (k n : ℕ) := box (fun _ : Fin k => 0) 4 n

def inc (k n : ℕ) : (Fin k → Mode n) ↪ (Fin k → Mode (n+1)) :=
  ⟨fun a i => (Fin.castSucc (a i).1, (a i).2),by
    intro a b eq
    funext i
    have g := congrFun eq i
    exact Prod.ext (Fin.ext (congrArg (fun t => t.1.val) g))
      (congrArg (fun t : Mode (n+1) => t.2) g)⟩

theorem outside {k n : ℕ} (a : Fin k → Mode (n+1)) (ha : a ∉ univ.map (inc k n)) :
    (↑n+1:ℝ)^2 ≤ level (freq (n+1)) (fun _ => 0) a := by
  have top : ∃ i, (a i).1.val = n := by
    by_contra! h
    let b := fun i => ((⟨(a i).1.val, by
      have hh := (a i).1.isLt
      have := h i
      omega⟩ : Fin n), (a i).2)
    exact ha (mem_map.mpr ⟨b,mem_univ _,by ext i <;> rfl⟩)
  obtain ⟨i,hi⟩ := top
  apply le_trans _ (single_le_sum (f:=fun t => freq (n+1) (a t)*exp 0)
    (fun _ _ => (mul_pos (pos _ _) (exp_pos _)).le) (mem_univ i))
  simp [freq,hi]

theorem step (k n : ℕ) :
    B k (n+1) ≤ B k n + (((n+1:ℝ)*2)^k-(n*2:ℝ)^k)/(n+1:ℝ)^8 := by
  let S := univ.map (inc k n)
  let f := fun a : Fin k → Mode (n+1) =>
    (1/level (freq (n+1)) (fun _ => 0) a)^(4:ℝ)
  have hS : S ⊆ univ := subset_univ S
  have hc : ((univ \ S).card:ℝ) = ((n+1:ℝ)*2)^k-(n*2:ℝ)^k := by
    rw [card_sdiff_of_subset hS,Nat.cast_sub (card_le_card hS)]
    simp [S,Mode]
  change ∑ a, f a ≤ _
  rw [←sum_sdiff hS,add_comm]
  have old : ∑ a ∈ S, f a = B k n := by
    unfold S
    rw [sum_map]
    rfl
  rw [old,←hc]
  apply add_le_add_right
  calc
    _ ≤ ∑ _a ∈ univ \ S, 1/(n+1:ℝ)^8 := by
      apply sum_le_sum
      intro a ha
      have g := outside a (mem_sdiff.mp ha).2
      have p : 0 < (n+1:ℝ)^2 := by positivity
      unfold f
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,rpow_natCast,div_pow,one_pow,
          show (n+1:ℝ)^8 = ((n+1:ℝ)^2)^4 by ring]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ p.le g 4)
    _ = _ := by simp [div_eq_mul_inv]

theorem telescope {m : ℝ} (hm : 3 ≤ m) :
    2/m^6 ≤ 1/m^5 - 1/(m+1)^5 := by
  have p : 0 < m := by linarith
  field_simp
  generalize h : m-3 = t
  have ht : 0 ≤ t := by linarith
  rw [show m = t+3 by linarith]
  rw [←sub_nonneg]
  ring_nf
  positivity

def factor (k : ℕ) : ℝ := if k=1 then 1/2 else if k=2 then 2 else 12

theorem number {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 3)
    {m : ℝ} (hm : 3 ≤ m) :
    (m*2)^k-((m-1)*2)^k ≤ factor k*(2*m^2) := by
  have h : k=1 ∨ k=2 ∨ k=3 := by omega
  rcases h with rfl|rfl|rfl <;> norm_num [factor] <;> nlinarith

theorem telescoping {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 3)
    {n : ℕ} (hn : 2 ≤ n) :
    B k (n+1) + factor k/(n+1+1:ℝ)^5 ≤ B k n + factor k/(n+1:ℝ)^5 := by
  let m := (n:ℝ)+1
  have hm : 3 ≤ m := by
    unfold m
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have pos : 0 < m := by linarith
  have g := number hk hk' hm
  rw [show m-1=(n:ℝ) by unfold m; ring] at g
  have fac : 0 ≤ factor k := by unfold factor; split_ifs <;> norm_num
  have incBound : ((m*2)^k-(n*2:ℝ)^k)/m^8 ≤ factor k/m^5 - factor k/(m+1)^5 := calc
    _ ≤ (factor k*(2*m^2))/m^8 := div_le_div_of_nonneg_right g (by positivity)
    _ = factor k*(2/m^6) := by field_simp
    _ ≤ factor k*(1/m^5 - 1/(m+1)^5) := mul_le_mul_of_nonneg_left (telescope hm) fac
    _ = _ := by ring
  unfold m at incBound
  linarith [step k n]

theorem finite {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 3)
    {n : ℕ} (hn : 2 ≤ n) :
    B k n + factor k/(n+1:ℝ)^5 ≤ B k 2 + factor k/3^5 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Nat.cast_succ]
    exact (telescoping hk hk' hn).trans ih

theorem bound {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 3) :
    total (fun _ : Fin k => 0) 4 ≤ B k 2 + factor k/3^5 := by
  let : NeZero k := ⟨(show 0 < k from hk).ne'⟩
  apply le_of_tendsto (convergence _ (by rw [Fintype.card_fin]; norm_cast; omega))
  filter_upwards [eventually_ge_atTop 2] with n hn
  have fac : 0 ≤ factor k := by unfold factor; split_ifs <;> norm_num
  exact le_trans (le_add_of_nonneg_right (by positivity)) (finite hk hk' hn)

end BoxTail
