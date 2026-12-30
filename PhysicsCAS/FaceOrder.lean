module

public import PhysicsCAS.FaceCriterion

/-! A single deleted face suffices. Remove the most expensive term and
assign any remaining shape by permutation. -/
@[expose] public section
noncomputable section
namespace FaceOrder
open Real Finset Filter Topology MellinBox RadialSeries Rectangular FaceCriterion
set_option maxHeartbeats 2000000

variable {ι : Type*} [DecidableEq ι]

theorem reindex_box (e : ι ↪ ι) (s : Finset ι) {u : ℝ} (hu : 0 < u)
    (b : ι → ℝ) (M : ℕ) :
    partialSum (s.map e) u b M = partialSum s u (fun i => b (e i)) M := by
  apply mul_right_cancel₀ (Gamma_pos_of_pos hu).ne'
  rw [←Rectangular.gamma _ _ _ hu,←Rectangular.gamma _ _ _ hu]
  unfold EscapeLaw.proper
  rw [card_map]
  refine sum_congr rfl fun k _ => ?_
  rw [powersetCard_map,sum_map]
  refine sum_congr rfl fun t _ => ?_
  change (∫ y : ℝ, exp (u*y) * ∏ i ∈ t.map e, theta (freq M) (y + b i)) = _
  simp only [prod_map]

theorem reindex (e : ι ↪ ι) (s : Finset ι) {u : ℝ} (hu : s.card < 2*u)
    (b : ι → ℝ) : F (s.map e) u b = F s u (fun i => b (e i)) := by
  apply tendsto_nhds_unique (converge (s.map e) b (by rw [card_map]; exact hu))
  apply (converge s _ hu).congr'
  have up : 0 < u := by linarith [Nat.cast_nonneg (α:=ℝ) s.card]
  exact Filter.Eventually.of_forall fun n => (reindex_box e s up b n).symm

theorem swap (s : Finset ι) {j a : ι} (hj : j ∈ s) (ha : a ∈ s) :
    (s.erase a).map (Equiv.swap a j).toEmbedding = s.erase j := by
  have e : s.map (Equiv.swap a j).toEmbedding = s := by
    apply eq_of_subset_of_card_le _ (by rw [card_map])
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
    change Equiv.swap a j x ∈ s
    by_cases p : x = a
    · simpa [p] using hj
    by_cases q : x = j
    · simpa [q] using ha
    rw [Equiv.swap_apply_of_ne_of_ne p q]
    exact hx
  rw [map_erase,e]
  simp

theorem maximum {s : Finset ι} {a : ι} (ha : a ∈ s) {u : ℝ} (hu : s.card < 2*u)
    (A : ι → ℝ) (hA : ∀ i ∈ s, 0 ≤ A i) (top : ∀ i ∈ s, A i ≤ A a) :
    (∃ M, ∀ b : ι → ℝ, (∑ i ∈ s, b i = 0) → M ≤ energy s u A b) ↔
    (∀ b, F (s.erase a) u b ≤ FaceCriterion.cost (s.erase a) u A b) := by
  rw [criterion ⟨a,ha⟩ hu A hA]
  refine ⟨fun h => h a ha,?_⟩
  intro h j hj b
  let e := (Equiv.swap a j).toEmbedding
  have sw : (s.erase a).map e = s.erase j := swap s hj ha
  rw [←sw,reindex e _ (lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (erase_subset a s))) hu)]
  refine le_trans (h _) ?_
  unfold FaceCriterion.cost
  rw [sum_map]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  change A i ≤ A (Equiv.swap a j i)
  by_cases d : i = j
  · subst i
    rw [Equiv.swap_apply_right]
    exact top j hj
  rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hi).1 d]

end FaceOrder
