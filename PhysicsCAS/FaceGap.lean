module

public import PhysicsCAS.FaceInterior
public import PhysicsCAS.FaceContact
public import PhysicsCAS.AffineRays

/-! At the straight-ray threshold, universal stability holds precisely
when the cheapest n-1 prices are equal. Any nonuniform choice among
them admits a rescaling separating rays from translated rays. -/
@[expose] public section
noncomputable section
namespace FaceGap
open Real Finset Filter Topology MellinBox RadialSeries Rectangular FaceCriterion AxisRemoval
set_option maxHeartbeats 2700000

variable {ι : Type*} [DecidableEq ι]

theorem equal {s t : Finset ι} (sub : t ⊆ s) (ht : t.Nonempty)
    {u : ℝ} (hu : s.card < 2*u) (A : ι → ℝ)
    (touch : ∑ j ∈ t, A j = C t.card u)
    (safe : ∀ b, F s u b ≤ FaceCriterion.cost s u A b) :
    ∀ i ∈ s, ∀ j ∈ s, A i = A j := by
  have e : t = s := by
    by_contra ne
    exact (FaceInterior.strict (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩) ht hu A safe).ne touch.symm
  subst t
  intro i hi j hj
  have sc : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr ht
  exact mul_left_cancel₀ sc.ne' ((FaceContact.contact hu A safe touch hi).trans
    (FaceContact.contact hu A safe touch hj).symm)

theorem uniform {s : Finset ι} {a : ι} (ha : a ∈ s) (hn : 2 ≤ s.card)
    {u : ℝ} (hu : s.card < 2*u) (A : ι → ℝ) (top : ∀ i ∈ s, A i ≤ A a)
    (eq : ∀ i ∈ s.erase a, ∀ j ∈ s.erase a, A i = A j)
    (rays : C (s.erase a).card u ≤ ∑ i ∈ s.erase a, A i) :
    ∃ L, ∀ b : ι → ℝ, (∑ i ∈ s, b i = 0) → L ≤ energy s u A b := by
  have card := card_erase_of_mem ha
  have p : 0 < (s.erase a).card := by omega
  obtain ⟨i,hi⟩ := card_pos.mp p
  have h : Rectangular.cost s.card u ≤ A i := by
    unfold Rectangular.cost
    rw [←card,div_le_iff₀ (by exact_mod_cast p : (0:ℝ)<(s.erase a).card),mul_comm]
    rw [sum_congr rfl (fun j hj => eq j hj i hi),sum_const,nsmul_eq_mul] at rays
    exact rays
  refine ⟨_,fun b hb => (Rectangular.stable s hn hu (A i) h b hb).trans ?_⟩
  unfold energy FaceCriterion.cost
  rw [mul_sum]
  refine sub_le_sub ?_ le_rfl
  apply sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  by_cases d : j=a
  · rw [d]
    exact top i (mem_erase.mp hi).2
  exact le_of_eq (eq i hi j (mem_erase.mpr ⟨d,hj⟩))

/-- Saturation is required only for one subset of the cheapest face. -/
theorem boundary {s : Finset ι} {a : ι} (ha : a ∈ s) (hn : 2 ≤ s.card)
    {u : ℝ} (hu : s.card < 2*u) (A : ι → ℝ) (hA : ∀ i ∈ s, 0 ≤ A i)
    (top : ∀ i ∈ s, A i ≤ A a)
    (rays : C (s.erase a).card u ≤ ∑ i ∈ s.erase a, A i)
    {t : Finset ι} (ht : t.Nonempty) (sub : t ⊆ s.erase a)
    (touch : ∑ j ∈ t, A j = C t.card u) :
    (∃ L, ∀ b : ι → ℝ, (∑ i ∈ s, b i = 0) → L ≤ energy s u A b) ↔
    ∀ i ∈ s.erase a, ∀ j ∈ s.erase a, A i = A j := by
  constructor
  · intro h
    exact equal sub ht ((Nat.cast_le.mpr (card_le_card (erase_subset a s))).trans_lt hu)
      A touch ((FaceOrder.maximum ha hu A hA top).mp h)
  exact fun eq => uniform ha hn hu A top eq rays

omit [DecidableEq ι] in
theorem positive {s : Finset ι} (hs : s.Nonempty) {u : ℝ} (hu : s.card < 2*u) :
    0 < C s.card u := by
  apply lt_of_lt_of_le _ (origin_le 1 hu)
  unfold origin
  have all (k : ℕ) (hk : k ∈ Icc 1 s.card) : 0 < box (fun _ : Fin k => 0) u 1 := by
    let : NeZero k := ⟨(show 0 < k from (mem_Icc.mp hk).1).ne'⟩
    let : Nonempty (Mode 1) := ⟨(0,true)⟩
    exact sum_pos (fun a _ => rpow_pos_of_pos
      (one_div_pos.mpr (MellinBox.positive _ (pos 1) _ a)) _) univ_nonempty
  refine sum_pos (fun k hk => mul_pos ?_ (all k hk)) ⟨1,mem_Icc.mpr ⟨le_rfl,card_pos.mpr hs⟩⟩
  exact_mod_cast Nat.choose_pos (mem_Icc.mp hk).2

/-- One can drop the most expensive coordinate in the finite test as well. -/
theorem replace {s t : Finset ι} {a : ι} (_ha : a ∈ s) (sub : t ⊂ s)
    (ht : t.Nonempty) (A : ι → ℝ) (top : ∀ i ∈ s, A i ≤ A a) :
    ∃ q ∈ supports (s.erase a), q.card = t.card ∧ ∑ i ∈ q, A i ≤ ∑ i ∈ t, A i := by
  by_cases h : a ∈ t
  · obtain ⟨j,hj,nj⟩ := exists_of_ssubset sub
    have ne : j ≠ a := fun eq => nj (eq.symm ▸ h)
    have no : j ∉ t.erase a := fun p => nj (mem_erase.mp p).2
    refine ⟨insert j (t.erase a),AxisRemoval.mem.mpr ⟨insert_nonempty _ _,?_⟩,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|p
      · exact mem_erase.mpr ⟨ne,hj⟩
      exact erase_subset_erase _ sub.1 p
    · rw [card_insert_of_notMem no,card_erase_add_one h]
    · rw [sum_insert no,sum_erase_eq_sub h]
      linarith [top j hj]
  exact ⟨t,AxisRemoval.mem.mpr ⟨ht,subset_erase.mpr ⟨sub.1,h⟩⟩,rfl,le_rfl⟩

end FaceGap
