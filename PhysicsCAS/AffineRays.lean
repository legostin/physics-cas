module

public import PhysicsCAS.FaceCriterion

/-! The leading coefficient on an affine ray remembers the initial ratios
of all axes shrinking at the maximal rate. -/
@[expose] public section
noncomputable section
namespace AffineRays
open Real Finset Filter Topology MellinBox RadialSeries Rectangular FaceCriterion AxisRemoval
set_option maxHeartbeats 1700000

variable {ι : Type*} [DecidableEq ι]

theorem shifted {s : Finset ι} (hs : s.Nonempty) {u : ℝ} (hu : s.card < 2*u)
    (b c : ι → ℝ) (r : ℝ) (eq : ∀ i ∈ s, c i = b i - r) :
    term u c s = exp (u*r) * term u b s := by
  let : Nonempty s := hs.to_subtype
  have h : (Fintype.card s:ℝ) < 2*u := by rwa [Fintype.card_coe]
  apply tendsto_nhds_unique (convergence (fun i : s => c i) h)
  apply ((convergence (fun i : s => b i) h).const_mul (exp (u*r))).congr'
  exact Filter.Eventually.of_forall fun n => (scale_box s hs u b c r eq n).symm

theorem decay_bound {s : Finset ι} (hs : s.Nonempty) {u : ℝ} (hu : s.card < 2*u)
    (b : ι → ℝ) : term u b s ≤ exp (-u*((∑ i ∈ s, b i)/s.card)) * AxisRemoval.bound s u s := by
  let r := (∑ i ∈ s, b i)/(s.card:ℝ)
  let c := fun i => b i-r
  have z : ∑ i ∈ s, c i = 0 := by
    have sc : (s.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
    simp only [c,r,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ sc,sub_self]
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image c hs
  have h := term_bound hj (Subset.refl s) c z hmax hu
  rw [shifted hs hu c b (-r) (fun i _ => by simp [c]),mul_neg,←neg_mul]
  exact mul_le_mul_of_nonneg_left h (exp_pos _).le

def path (b v : ι → ℝ) (x : ℝ) (i : ι) := b i + x*v i

theorem decay {s : Finset ι} (hs : s.Nonempty) {u : ℝ} (hu : s.card < 2*u)
    (b v : ι → ℝ) (hv : 0 < ∑ i ∈ s, v i) :
    Tendsto (fun x => term u (path b v x) s) atTop (𝓝 0) := by
  let f := fun x => -u*((∑ i ∈ s, path b v x i)/s.card)
  have sc : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have up : 0 < u := by linarith
  have h : Tendsto f atTop atBot := by
    have d : -u*((∑ i ∈ s, v i)/s.card) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by positivity)
    apply (tendsto_atBot_add_const_right _ (-u*((∑ i ∈ s, b i)/s.card))
      (tendsto_id.atTop_mul_const_of_neg d)).congr'
    refine Eventually.of_forall fun x => ?_
    simp only [f,path,sum_add_distrib,←mul_sum,id]
    ring
  have g := (Real.tendsto_exp_atBot.comp h).mul_const (AxisRemoval.bound s u s)
  rw [zero_mul] at g
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g
    (fun _ => term_nonneg _ _ hs hu) (fun _ => decay_bound hs hu _)

theorem face {s : Finset ι} {u : ℝ} (hu : s.card < 2*u) (b v : ι → ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i) :
    Tendsto (fun x => F s u (path b v x)) atTop (𝓝 (F (s.filter (fun i => v i=0)) u b)) := by
  let t := s.filter (fun i => v i=0)
  have f : supports t = (supports s).filter (fun q => q ⊆ t) := by
    ext q
    rw [mem_filter,AxisRemoval.mem,AxisRemoval.mem]
    exact ⟨fun h => ⟨⟨h.1,h.2.trans (filter_subset _ _)⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  simp_rw [flatten]
  rw [f,sum_filter]
  refine tendsto_finsetSum _ fun q hq => ?_
  obtain ⟨hq',sub⟩ := AxisRemoval.mem.mp hq
  have qu := (Nat.cast_le.mpr (card_le_card sub)).trans_lt hu
  by_cases h : q ⊆ t
  · rw [ite_eq_left h]
    apply tendsto_const_nhds.congr'
    refine Eventually.of_forall fun x => ?_
    have e := shifted hq' qu b (path b v x) 0
      (fun i hi => by simp [path,(mem_filter.mp (h hi)).2])
    simpa using e.symm
  · rw [ite_eq_right h]
    obtain ⟨i,hi,ne⟩ := not_subset.mp h
    have p : 0 < v i := lt_of_le_of_ne (hv i (sub hi)) fun z =>
      ne (mem_filter.mpr ⟨sub hi,z.symm⟩)
    exact decay hq' qu b v (sum_pos' (fun j hj => hv j (sub hj)) ⟨i,hi,p⟩)

omit [DecidableEq ι] in
theorem costs {s : Finset ι} {u : ℝ} (hu : s.card < 2*u) (A b v : ι → ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i) :
    Tendsto (fun x => FaceCriterion.cost s u A (path b v x)) atTop
      (𝓝 (FaceCriterion.cost (s.filter (fun i => v i=0)) u A b)) := by
  have up : 0 < u := by linarith [Nat.cast_nonneg (α:=ℝ) s.card]
  unfold FaceCriterion.cost
  rw [sum_filter]
  refine tendsto_finsetSum _ fun i hi => ?_
  by_cases h : v i=0
  · simp only [h,path,mul_zero,add_zero,ite_true]
    exact tendsto_const_nhds
  rw [ite_eq_right h]
  have d := mul_neg_of_neg_of_pos (neg_lt_zero.mpr up) (lt_of_le_of_ne (hv i hi) (Ne.symm h))
  have g := Real.tendsto_exp_atBot.comp
    (tendsto_atBot_add_const_right _ (-u*b i) (tendsto_id.atTop_mul_const_of_neg d))
  have e := g.const_mul (A i)
  rw [mul_zero] at e
  refine e.congr' (Eventually.of_forall fun x => ?_)
  simp only [path,Function.comp_apply,id]
  ring_nf

/-- Scale out the fastest exponential, leaving the full face energy. -/
theorem leading {s : Finset ι} {u : ℝ} (hu : s.card < 2*u)
    (A b v : ι → ℝ) (m : ℝ) (hv : ∀ i ∈ s, m ≤ v i) :
    Tendsto (fun x => exp (u*(x*m))*energy s u A (path b v x)) atTop
      (𝓝 (energy (s.filter (fun i => v i=m)) u A b)) := by
  let w := fun i => v i - m
  have h : ∀ i ∈ s, 0 ≤ w i := fun i hi => sub_nonneg.mpr (hv i hi)
  have eq : (s.filter (fun i => v i=m)) = s.filter (fun i => w i=0) := by
    ext i
    simp [w,sub_eq_zero]
  rw [eq]
  apply ((costs hu A b w h).sub (face hu b w h)).congr'
  refine Eventually.of_forall fun x => ?_
  have d (i : ι) (_ : i ∈ s) : path b w x i = path b v x i - x*m := by
    unfold path w
    ring
  dsimp only [energy]
  rw [cost_scale s u A _ _ _ d,scale hu _ _ _ d,mul_sub]

theorem positive {s : Finset ι} {u : ℝ} (hu : s.card < 2*u)
    (A b v : ι → ℝ) {m : ℝ} (hm : m < 0) (hv : ∀ i ∈ s, m ≤ v i)
    (hp : 0 < energy (s.filter (fun i => v i=m)) u A b) :
    Tendsto (fun x => energy s u A (path b v x)) atTop atTop := by
  have up : 0 < u := by linarith [Nat.cast_nonneg (α:=ℝ) s.card]
  have f := tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const
    (mul_pos up (neg_pos.mpr hm)))
  apply (f.atTop_mul_pos hp (leading hu A b v m hv)).congr'
  refine Eventually.of_forall fun x => ?_
  simp only [Function.comp_apply,id,←mul_assoc,←exp_add]
  rw [show x*u*(-m)+u*x*m = 0 by ring,exp_zero,one_mul]

theorem negative {s : Finset ι} {u : ℝ} (hu : s.card < 2*u)
    (A b v : ι → ℝ) {m : ℝ} (hm : m < 0) (hv : ∀ i ∈ s, m ≤ v i)
    (hp : energy (s.filter (fun i => v i=m)) u A b < 0) :
    Tendsto (fun x => energy s u A (path b v x)) atTop atBot := by
  have up : 0 < u := by linarith [Nat.cast_nonneg (α:=ℝ) s.card]
  have f := tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const
    (mul_pos up (neg_pos.mpr hm)))
  apply (f.atTop_mul_neg hp (leading hu A b v m hv)).congr'
  refine Eventually.of_forall fun x => ?_
  simp only [Function.comp_apply,id,←mul_assoc,←exp_add]
  rw [show x*u*(-m)+u*x*m = 0 by ring,exp_zero,one_mul]

end AffineRays
