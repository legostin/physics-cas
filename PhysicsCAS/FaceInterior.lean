module

public import PhysicsCAS.FaceCriterion

/-! At a finite price a dominating linear form cannot touch on a proper
subface. Adding one large axis leaves arbitrarily many mixed modes of
the same order as the price of that axis. -/
@[expose] public section
noncomputable section
namespace FaceInterior
open Real Finset Filter Topology MellinBox RadialSeries Rectangular FaceCriterion AxisRemoval
set_option maxHeartbeats 2500000

variable {ι : Type*} [DecidableEq ι]

theorem extra {s t q : Finset ι} (ht : t ⊆ s) (hq : q.Nonempty)
    (sub : q ⊆ s) (miss : ¬ q ⊆ t) (b : ι → ℝ) {u : ℝ} (hu : s.card < 2*u) :
    term u b q + F t u b ≤ F s u b := by
  rw [flatten,flatten,←sum_sdiff (AxisRemoval.mono ht)]
  apply add_le_add_left
  have mem : q ∈ supports s \ supports t :=
    mem_sdiff.mpr ⟨AxisRemoval.mem.mpr ⟨hq,sub⟩,fun h => miss (AxisRemoval.mem.mp h).2⟩
  refine single_le_sum (f:=term u b) ?_ mem
  intro a ha
  have v := AxisRemoval.mem.mp (mem_sdiff.mp ha).1
  exact term_nonneg _ _ v.1 ((Nat.cast_le.mpr (card_le_card v.2)).trans_lt hu)

def selected {i j : ι} (_ne : i ≠ j) {n : ℕ} (hn : 0<n) :
    Fin n ↪ (↥({i,j} : Finset ι) → Mode n) :=
  ⟨fun a k => (if (k:ι)=i then a else ⟨0,hn⟩,true),by
    intro a b h
    have g := congrArg Prod.fst (congrFun h (⟨i,by simp⟩ : ↥({i,j} : Finset ι)))
    simpa using g⟩

theorem mixed {i j : ι} (ne : i ≠ j) {n : ℕ} (hn : 0<n)
    (b : ι → ℝ) (hi : b i = 0) (hj : b j = log (n^2:ℝ))
    {u : ℝ} (hu : (({i,j} : Finset ι).card:ℝ) < 2*u) :
    n * (1/(2:ℝ))^u * exp (-u*b j) ≤ term u b {i,j} := by
  let t : Finset ι := {i,j}
  let : Nonempty t := ⟨⟨i,by simp [t]⟩⟩
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have up : 0 < u := by linarith [Nat.cast_nonneg (α:=ℝ) t.card]
  apply le_trans _ (le_ciSup (RadialSeries.bound (fun x : t => b x)
    (by rw [Fintype.card_coe]; exact hu)) n)
  unfold box series
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map (selected ne hn)))
    (fun a _ _ => rpow_nonneg (one_div_nonneg.mpr (MellinBox.positive _ (pos _) _ _).le) _))
  rw [sum_map]
  have eq : n * (1/(2:ℝ))^u * exp (-u*b j) =
      ∑ _k : Fin n, (1/(2*n^2:ℝ))^u := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc,hj,
      neg_mul,exp_neg,mul_comm u,Real.exp_mul,exp_log (by positivity : (0:ℝ)<n^2),
      ←one_div ((n^2:ℝ)^u),←one_rpow u,←div_rpow (by positivity) (by positivity),
      ←mul_rpow (by positivity) (by positivity)]
    ring_nf
  rw [eq]
  apply sum_le_sum
  intro a _
  have h : level (freq n) (fun x : t => b x) (selected ne hn a) ≤ 2*n^2 := by
    let f := fun x => if x=i then (((a.val+1:ℕ):ℝ))^2 * exp (b x) else exp (b x)
    have e : level (freq n) (fun x : t => b x) (selected ne hn a) = ∑ x ∈ t, f x := by
      unfold level
      rw [←sum_attach t f]
      apply sum_congr rfl
      intro k _
      by_cases p : (k:ι)=i <;> simp [f,selected,freq,p]
    rw [e,show t=({i,j}:Finset ι) from rfl,sum_pair ne]
    simp only [f,ite_true,ite_eq_right ne.symm,hi,hj,exp_zero,mul_one,exp_log (by positivity : (0:ℝ)<n^2)]
    have val : (((a.val+1:ℕ):ℝ)) ≤ n := by exact_mod_cast a.isLt
    nlinarith
  exact Real.rpow_le_rpow (by positivity)
    (one_div_le_one_div_of_le (MellinBox.positive _ (pos _) _ _) h) up.le

theorem strict {s t : Finset ι} (sub : t ⊂ s) (ht : t.Nonempty)
    {u : ℝ} (hu : s.card < 2*u) (A : ι → ℝ)
    (safe : ∀ b, F s u b ≤ FaceCriterion.cost s u A b) :
    C t.card u < ∑ i ∈ t, A i := by
  obtain ⟨i,hi⟩ := ht
  obtain ⟨j,hj,nj⟩ := exists_of_ssubset sub
  have ne : i ≠ j := by rintro rfl; contradiction
  let D := ∑ i ∈ s \ t, A i
  have ph : 0 < (1/(2:ℝ))^u := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (D / ((1/(2:ℝ))^u)))
  have np : 0 < n := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hn)
  have d : D < n * (1/(2:ℝ))^u := (div_lt_iff₀ ph).mp ((le_max_right _ _).trans_lt hn)
  let x := log (n^2:ℝ)
  let b := fun k => if k ∈ t then 0 else x
  have zero (k : ι) (hk : k ∈ t) : b k = 0 := ite_eq_left hk
  have subq : ({i,j}:Finset ι) ⊆ s := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact sub.1 hi
    · exact hj
  have miss : ¬({i,j}:Finset ι) ⊆ t := fun h => nj (h (by simp))
  have m := mixed ne np b (zero i hi) (ite_eq_right nj)
    ((Nat.cast_le.mpr (card_le_card subq)).trans_lt hu)
  have tot := (extra sub.1 (by simp : ({i,j}:Finset ι).Nonempty) subq miss b hu).trans (safe b)
  have small := (Nat.cast_le.mpr (card_le_card sub.1)).trans_lt hu
  have ft : F t u b = C t.card u := by
    rw [FaceCriterion.scale small (fun _ => 0) b 0 (fun k hk => by simp [zero k hk]),
      Rectangular.at_zero t small,mul_zero,exp_zero,one_mul]
  have cost : FaceCriterion.cost s u A b = D*exp (-u*b j) + ∑ k ∈ t, A k := by
    unfold FaceCriterion.cost D
    rw [←sum_sdiff sub.1,sum_mul]
    congr 1
    · refine sum_congr rfl fun k hk => ?_
      simp [b,(mem_sdiff.mp hk).2,nj]
    · refine sum_congr rfl fun k hk => ?_
      simp [zero k hk]
  rw [ft,cost] at tot
  linarith only [tot,m,mul_lt_mul_of_pos_right d (exp_pos (-u*b j))]

end FaceInterior
