module

public import PhysicsCAS.FaceGap

/-! Any strictly positive prices that are nonconstant on the cheapest
face have a common rescaling for which all origin rays go up and some
fixed-volume affine ray goes down. -/
@[expose] public section
noncomputable section
namespace Separation
open Real Finset Filter Topology Rectangular FaceCriterion AxisRemoval AffineRays
set_option maxHeartbeats 3500000

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem mul_cost (t : Finset ι) (u : ℝ) (A b : ι → ℝ) (r : ℝ) :
    FaceCriterion.cost t u (fun i => r*A i) b = r * FaceCriterion.cost t u A b := by
  unfold FaceCriterion.cost
  simp only [mul_sum,mul_assoc]

theorem prices {s : Finset ι} {a : ι} (ha : a ∈ s) (hn : 2 ≤ s.card)
    {u : ℝ} (hu : s.card < 2*u) (A : ι → ℝ) (hA : ∀ i ∈ s, 0 < A i)
    (top : ∀ i ∈ s, A i ≤ A a)
    (ne : ¬ ∀ i ∈ s.erase a, ∀ j ∈ s.erase a, A i = A j) :
    ∃ r : ℝ, 0 < r ∧
      (∀ q : Finset ι, q.Nonempty → q ⊂ s → C q.card u < ∑ i ∈ q, r*A i) ∧
      (∃ b, FaceCriterion.cost (s.erase a) u (fun i => r*A i) b < F (s.erase a) u b) := by
  let t := s.erase a
  have sub : t ⊆ s := erase_subset _ _
  have ht : t.Nonempty := card_pos.mp (by unfold t; rw [card_erase_of_mem ha]; omega)
  have sn : (supports t).Nonempty := ⟨t,AxisRemoval.mem.mpr ⟨ht,Subset.refl _⟩⟩
  let price := fun q : Finset ι => ∑ i ∈ q, A i
  let ratio := fun q : Finset ι => C q.card u / price q
  have hp (q : Finset ι) (h : q ∈ supports t) : 0 < price q := by
    obtain ⟨n,e⟩ := AxisRemoval.mem.mp h
    exact sum_pos (fun i hi => hA i (sub (e hi))) n
  obtain ⟨q,hq,opt⟩ := exists_max_image (supports t) ratio sn
  let z := ratio q
  have pos : 0 < z := div_pos (FaceGap.positive (AxisRemoval.mem.mp hq).1
    ((Nat.cast_le.mpr (card_le_card ((AxisRemoval.mem.mp hq).2.trans sub))).trans_lt hu)) (hp q hq)
  have touch : ∑ i ∈ q, z*A i = C q.card u := by
    rw [←mul_sum]
    exact div_mul_cancel₀ _ (hp q hq).ne'
  have weak : ¬ ∀ b, F t u b ≤ FaceCriterion.cost t u (fun i => z*A i) b := by
    intro all
    have h := FaceGap.equal (AxisRemoval.mem.mp hq).2 (AxisRemoval.mem.mp hq).1
      ((Nat.cast_le.mpr (card_le_card sub)).trans_lt hu) _ touch all
    exact ne fun i hi j hj => mul_left_cancel₀ pos.ne' (h i hi j hj)
  push Not at weak
  obtain ⟨b,hb⟩ := weak
  rw [mul_cost] at hb
  have c : 0 < FaceCriterion.cost t u A b :=
    sum_pos (fun i hi => mul_pos (hA i (sub hi)) (exp_pos _)) ht
  obtain ⟨r,hr,hr'⟩ := exists_between ((lt_div_iff₀ c).mpr hb)
  refine ⟨r,pos.trans hr,?_,b,?_⟩
  · intro e he es
    obtain ⟨l,hl,card,le⟩ := FaceGap.replace ha es he A top
    rw [←mul_sum,←card]
    exact lt_of_lt_of_le ((div_lt_iff₀ (hp l hl)).mp ((opt l hl).trans_lt hr))
      (mul_le_mul_of_nonneg_left le (pos.trans hr).le)
  rw [mul_cost]
  exact (lt_div_iff₀ c).mp hr'

/-- Every nonzero direction on the fixed-volume slice. -/
theorem rise {s : Finset ι} {u : ℝ} (hu : s.card < 2*u) (A : ι → ℝ)
    (ray : ∀ q : Finset ι, q.Nonempty → q ⊂ s → C q.card u < ∑ i ∈ q, A i)
    (v : ι → ℝ) (hv : ∑ i ∈ s, v i = 0) (ne : ∃ i ∈ s, v i ≠ 0) :
    Tendsto (fun x => energy s u A (fun i => x*v i)) atTop atTop := by
  obtain ⟨i,hi,d⟩ := exists_neg_of_sum_zero_of_exists_nonzero v hv ne
  obtain ⟨k,hk,p⟩ := exists_pos_of_sum_zero_of_exists_nonzero v hv ne
  obtain ⟨j,hj,hmin⟩ := exists_min_image s v ⟨i,hi⟩
  have neg := (hmin i hi).trans_lt d
  let q := s.filter (fun i => v i=v j)
  have hq : q.Nonempty := ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
  have h : q ⊂ s := ⟨filter_subset _ _,fun a => (neg.trans p).ne' (mem_filter.mp (a hk)).2⟩
  have e : 0 < energy q u A (fun _ => 0) := by
    unfold energy FaceCriterion.cost
    have lt := (Nat.cast_le.mpr (card_le_card h.1)).trans_lt hu
    simpa only [mul_zero,exp_zero,mul_one,at_zero q lt,sub_pos] using ray q hq h
  have eq (x : ℝ) : path (fun _ => 0) v x = fun i => x*v i := by funext i; simp [path]
  simpa only [eq] using AffineRays.positive hu A (fun _ => 0) v neg hmin e

theorem fall {s : Finset ι} {a : ι} (ha : a ∈ s)
    {u : ℝ} (hu : s.card < 2*u) (A b : ι → ℝ)
    (bad : FaceCriterion.cost (s.erase a) u A b < F (s.erase a) u b) :
    ∃ c v : ι → ℝ, (∀ x, ∑ i ∈ s, path c v x i = 0) ∧
      Tendsto (fun x => energy s u A (path c v x)) atTop atBot := by
  let t := s.erase a
  let c := fun i => if i=a then -(∑ j ∈ t, b j) else b i
  let v := fun i => if i=a then (t.card:ℝ) else -1
  have eq : ∀ i ∈ t, c i = b i - 0 :=
    fun i h => by simp [c,(mem_erase.mp h).1]
  refine ⟨c,v,?_,?_⟩
  · intro x
    rw [←sum_erase_add _ _ ha]
    have e (i : ι) (hi : i ∈ t) : path c v x i = b i + x*(-1) := by
      simp [path,c,v,(mem_erase.mp hi).1]
    rw [sum_congr rfl e,sum_add_distrib,sum_const,nsmul_eq_mul]
    simp only [path,c,v,ite_true]
    ring
  have low : ∀ i ∈ s, -1 ≤ v i := by
    intro i _
    unfold v
    split
    · linarith [Nat.cast_nonneg (α:=ℝ) t.card]
    · exact le_rfl
  have set : s.filter (fun i => v i = -1) = t := by
    ext i
    by_cases h : i=a
    · have ne : (t.card:ℝ) ≠ -1 := by linarith [Nat.cast_nonneg (α:=ℝ) t.card]
      simp [h,v,ne,t] at *
    · simp [h,t,v]
  apply AffineRays.negative hu A c v (by norm_num : (-1:ℝ)<0) low
  have d := (Nat.cast_le.mpr (card_le_card (erase_subset a s))).trans_lt hu
  rw [set,energy,cost_scale t u A b c 0 eq,FaceCriterion.scale d b c 0 eq,
    mul_zero,exp_zero,one_mul,one_mul]
  exact sub_neg.mpr bad

theorem separate {s : Finset ι} {a : ι} (ha : a ∈ s) (hn : 2 ≤ s.card)
    {u : ℝ} (hu : s.card < 2*u) (A : ι → ℝ) (hA : ∀ i ∈ s, 0 < A i)
    (top : ∀ i ∈ s, A i ≤ A a)
    (ne : ¬ ∀ i ∈ s.erase a, ∀ j ∈ s.erase a, A i = A j) :
    ∃ r : ℝ, 0 < r ∧
      (∀ w : ι → ℝ, (∑ i ∈ s, w i = 0) → (∃ i ∈ s, w i ≠ 0) →
        Tendsto (fun x => energy s u (fun i => r*A i) (fun i => x*w i)) atTop atTop) ∧
      (∃ c v : ι → ℝ, (∀ x, ∑ i ∈ s, path c v x i = 0) ∧
        Tendsto (fun x => energy s u (fun i => r*A i) (path c v x)) atTop atBot) := by
  obtain ⟨r,hr,ray,b,bad⟩ := prices ha hn hu A hA top ne
  exact ⟨r,hr,rise hu _ ray,fall ha hu _ b bad⟩

end Separation
