module

public import PhysicsCAS.AxisRemoval

/-! Unequal nonnegative prices at the marginal power. Boundedness on
a fixed volume slice is equivalent to domination on every deleted face,
at arbitrary relative scales on that face. -/
@[expose] public section
noncomputable section
namespace FaceCriterion
open Real Finset Filter Topology MellinBox RadialSeries Rectangular
set_option maxHeartbeats 1700000

variable {ι : Type*} [DecidableEq ι]

def cost (s : Finset ι) (u : ℝ) (A b : ι → ℝ) :=
  ∑ i ∈ s, A i * exp (-u*b i)

def energy (s : Finset ι) (u : ℝ) (A b : ι → ℝ) := cost s u A b - F s u b

omit [DecidableEq ι] in
theorem cost_scale (s : Finset ι) (u : ℝ) (A b c : ι → ℝ) (r : ℝ)
    (h : ∀ i ∈ s, c i = b i - r) :
    cost s u A c = exp (u*r) * cost s u A b := by
  unfold cost
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [h i hi, show -u*(b i-r) = u*r + -u*b i by ring,exp_add]
  ring

theorem scale_box (s : Finset ι) (hs : s.Nonempty) (u : ℝ) (b c : ι → ℝ)
    (r : ℝ) (h : ∀ i ∈ s, c i = b i - r) (n : ℕ) :
    box (fun i : s => c i) u n = exp (u*r) * box (fun i : s => b i) u n := by
  let : Nonempty s := hs.to_subtype
  unfold box series
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  let f := level (freq n) (fun i : s => b i) a
  have hf : 0 < f := MellinBox.positive _ (pos _) _ _
  have l : level (freq n) (fun i : s => c i) a = f / exp r := by
    unfold f level
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    rw [h i i.property,exp_sub,mul_div_assoc]
  rw [l,show 1 / (f / exp r) = exp r * (1/f) by field_simp,
    Real.mul_rpow (exp_pos _).le (by positivity),mul_comm u,Real.exp_mul]

theorem scale {s : Finset ι} {u : ℝ} (hu : s.card < 2*u) (b c : ι → ℝ) (r : ℝ)
    (h : ∀ i ∈ s, c i = b i - r) :
    F s u c = exp (u*r) * F s u b := by
  apply tendsto_nhds_unique (converge s c hu)
  apply ((converge s b hu).const_mul (exp (u*r))).congr'
  refine Filter.Eventually.of_forall fun n => ?_
  dsimp only [partialSum]
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨sub,card⟩ := mem_powersetCard.mp ht
  have hp : 0 < k := (mem_Icc.mp hk).1
  exact (scale_box t (card_pos.mp (card.symm ▸ hp)) u b c r (fun i hi => h i (sub hi)) n).symm

theorem stable {s : Finset ι} (hs : s.Nonempty) {u : ℝ} (hu : s.card < 2*u)
    (A : ι → ℝ) (hA : ∀ i ∈ s, 0 ≤ A i)
    (safe : ∀ j ∈ s, ∀ b, F (s.erase j) u b ≤ cost (s.erase j) u A b)
    (b : ι → ℝ) (hb : ∑ i ∈ s, b i = 0) :
    -AxisRemoval.budget s u ≤ energy s u A b := by
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image b hs
  have e := AxisRemoval.delete b hb hmax hu
  have c : cost (s.erase j) u A b ≤ cost s u A b :=
    sum_le_sum_of_subset_of_nonneg (erase_subset j s)
      (fun i hi _ => mul_nonneg (hA i hi) (exp_pos _).le)
  unfold energy
  linarith [safe j hj b]

/-- Extend a strict violation on a deleted face by a common contraction,
leaving all log radius differences on that face untouched. -/
theorem unstable {s : Finset ι} {j : ι} (hj : j ∈ s)
    {u : ℝ} (hu : s.card < 2*u) (A : ι → ℝ) (hA : 0 ≤ A j) (b : ι → ℝ)
    (h : cost (s.erase j) u A b < F (s.erase j) u b) (target : ℝ) :
    ∃ c : ι → ℝ, (∑ i ∈ s, c i = 0) ∧ energy s u A c < target := by
  let t := s.erase j
  let g := F t u b - cost t u A b
  have hg : 0 < g := sub_pos.mpr h
  let B := A j * exp (u * ∑ i ∈ t, b i)
  have up : 0 < u := by linarith [Nat.cast_nonneg (α:=ℝ) s.card]
  let r := max 0 ((B-target)/g)/u
  have pr : 0 ≤ r := div_nonneg (le_max_left _ _) up.le
  have gap : B-target < exp (u*r)*g := by
    rw [←div_lt_iff₀ hg,show u*r = max 0 ((B-target)/g) from mul_div_cancel₀ _ up.ne']
    exact lt_of_lt_of_le (by linarith [le_max_right 0 ((B-target)/g)])
      (add_one_le_exp _)
  let c := fun i => if i = j then t.card*r - ∑ k ∈ t, b k else b i - r
  have H : ∀ i ∈ t, c i = b i - r :=
    fun i hi => ite_eq_right (mem_erase.mp hi).1
  refine ⟨c,?_,?_⟩
  · rw [←sum_erase_add _ _ hj]
    change (∑ i ∈ t, c i) + c j = 0
    rw [sum_congr rfl H,sum_sub_distrib,sum_const,nsmul_eq_mul]
    simp only [c,ite_true]
    ring
  · have extra : A j * exp (-u*c j) ≤ B := by
      apply mul_le_mul_of_nonneg_left _ hA
      rw [exp_le_exp]
      simp only [c,ite_true]
      have hn : 0 ≤ u*((t.card:ℝ)*r) := by positivity
      linarith
    have sub : t ⊆ s := erase_subset _ _
    have e := AxisRemoval.lower sub c hu
    have p := scale (lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card sub)) hu) b c r H
    have q := cost_scale t u A b c r H
    have split : cost s u A c = cost t u A c + A j * exp (-u*c j) :=
      (sum_erase_add s (fun i => A i * exp (-u*c i)) hj).symm
    unfold energy
    unfold g at gap
    linarith only [gap,extra,split,e,p,q]

theorem criterion {s : Finset ι} (hs : s.Nonempty) {u : ℝ} (hu : s.card < 2*u)
    (A : ι → ℝ) (hA : ∀ i ∈ s, 0 ≤ A i) :
    (∃ M, ∀ b : ι → ℝ, (∑ i ∈ s, b i = 0) → M ≤ energy s u A b) ↔
    (∀ j ∈ s, ∀ b, F (s.erase j) u b ≤ cost (s.erase j) u A b) := by
  constructor
  · rintro ⟨M,hM⟩ j hj b
    by_contra! h
    obtain ⟨c,hc,e⟩ := unstable hj hu A (hA j hj) b h M
    exact e.not_ge (hM c hc)
  · exact fun h => ⟨_,stable hs hu A hA h⟩

end FaceCriterion
