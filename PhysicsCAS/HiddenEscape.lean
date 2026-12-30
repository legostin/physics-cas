module

public import PhysicsCAS.FourCube
public import PhysicsCAS.AffineRays

/-! An energy on four rectangular log axes that tends to positive infinity
on every nonzero ray from the origin, yet to negative infinity on a
translated ray in the same fixed-volume slice. -/
@[expose] public section
noncomputable section
namespace HiddenEscape
open Real Finset Filter Topology MellinBox RadialSeries Rectangular FaceCriterion AffineRays
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

abbrev I := Fin 4
def A (i : I) : ℝ := if i=0 then 202/100 else if i=3 then 3 else 5/2
def V (b : I → ℝ) := energy univ 4 A b
def v (i : I) : ℝ := if i=3 then 3 else -1
def b (i : I) : ℝ := if i=0 then 0 else if i=3 then -(2*log 2) else log 2
def face := (univ : Finset I).erase 3

theorem dim : ((univ : Finset I).card:ℝ) < 2*4 := by norm_num [I]

theorem face_bound (s : Finset I) (h : 1 ≤ s.card) (le : s.card ≤ 3) :
    0 < energy s 4 A (fun _ => 0) := by
  have d : (s.card:ℝ) < 2*4 := by norm_cast; omega
  unfold energy FaceCriterion.cost
  simp only [mul_zero,exp_zero,mul_one,at_zero s d]
  have lower : (s.card:ℝ)*(5/2)-48/100 ≤ ∑ i ∈ s, A i := calc
    _ ≤ ∑ i ∈ s, ((5:ℝ)/2 - if i=0 then 48/100 else 0) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq']
      split <;> linarith
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      unfold A
      split_ifs <;> norm_num
  obtain ⟨a,c,e⟩ := FourCube.cubes
  have cases : s.card=1 ∨ s.card=2 ∨ s.card=3 := by omega
  rcases cases with h|h|h <;> rw [h] at lower ⊢ <;> norm_num at lower <;> linarith

/-- Every ray through the equal-radius point is confining. -/
theorem through (w : I → ℝ) (hw : ∑ i, w i = 0) (hn : w ≠ 0) :
    Tendsto (fun x => V (fun i => x*w i)) atTop atTop := by
  have ne : ∃ i ∈ univ, w i ≠ 0 := by
    by_contra! h
    exact hn (funext fun i => h i (mem_univ i))
  obtain ⟨i,_,hi⟩ := exists_neg_of_sum_zero_of_exists_nonzero w hw ne
  obtain ⟨k,_,hk⟩ := exists_pos_of_sum_zero_of_exists_nonzero w hw ne
  obtain ⟨j,hj,hmin⟩ := exists_min_image univ w univ_nonempty
  have neg := (hmin i (mem_univ _)).trans_lt hi
  let t := univ.filter (fun i => w i=w j)
  have pos : 0 < t.card := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
  have sub : t ⊆ univ.erase k := subset_erase.mpr ⟨subset_univ _,fun h =>
    ((neg.trans hk).ne' (mem_filter.mp h).2)⟩
  have le : t.card ≤ 3 := by
    simpa [I] using card_le_card sub
  have e (x : ℝ) : path (fun _ => 0) w x = (fun i => x*w i) := by
    funext i
    simp [path]
  simpa only [V,e] using AffineRays.positive dim A (fun _ => 0) w neg hmin (face_bound t pos le)

def lengthSq (i : I) : ℚ := if i=0 then 1 else 2

theorem lengths (i : I) (hi : i ∈ face) : exp (b i) = (lengthSq i:ℝ) := by
  have h := (mem_erase.mp hi).1
  by_cases p : i=0
  · simp [b,lengthSq,p]
  simp [b,lengthSq,p,h,exp_log (by norm_num : (0:ℝ)<2)]

theorem layer (t : Finset I) (ht : t ⊆ face) :
    box (fun i : t => b i) 4 1 =
      ((2^t.card * (1 / ∑ i ∈ t, lengthSq i)^4 : ℚ):ℝ) := by
  have eq (a : t → Mode 1) : level (freq 1) (fun i : t => b i) a =
      ((∑ i ∈ t, lengthSq i : ℚ):ℝ) := by
    rw [Rat.cast_sum,←sum_attach]
    unfold level
    apply sum_congr rfl
    intro i _
    simp [freq,lengths i (ht i.property)]
  unfold box series
  simp_rw [eq]
  rw [sum_const,nsmul_eq_mul,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,rpow_natCast]
  simp [Mode]

def sample (t : Finset I) : ℚ := 2^t.card * (1 / ∑ i ∈ t, lengthSq i)^4
def head : ℚ := ∑ k ∈ Icc 1 face.card, ∑ t ∈ powersetCard k face, sample t

theorem strict : FaceCriterion.cost face 4 A b < F face 4 b := by
  have sub : face ⊆ univ := subset_univ _
  have d := (Nat.cast_le.mpr (card_le_card sub)).trans_lt dim
  have sum : partialSum face 4 b 1 = (head:ℝ) := by
    unfold head partialSum
    simp only [Rat.cast_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun t ht => ?_
    exact layer t (mem_powersetCard.mp ht).1
  have h : (933:ℚ)/400 < head := by decide +kernel
  apply lt_of_lt_of_le _ (Rectangular.lower face b 1 d)
  rw [sum]
  have cost : FaceCriterion.cost face 4 A b = 933/400 := by
    have e (i : I) (hi : i ∈ face) : exp (-4*b i) = (1/(lengthSq i:ℝ))^4 := by
      rw [←lengths i hi,neg_mul,exp_neg,one_div,inv_pow]
      norm_cast
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,exp_natCast_mul]
    have r : face = {0,1,2} := by decide
    unfold FaceCriterion.cost
    rw [sum_congr rfl (fun i hi => congrArg (fun x => A i*x) (e i hi)),r]
    norm_num [lengthSq,A]
  rw [cost]
  have e : (((933:ℚ)/400:ℚ):ℝ) < head := Rat.cast_lt.mpr h
  push_cast at e
  exact e

theorem escape : Tendsto (fun x => V (path b v x)) atTop atBot := by
  have eq : univ.filter (fun i => v i = -1) = face := by
    ext i
    by_cases h : i=3 <;> norm_num [v,face,h]
  have g : ∀ i ∈ univ, -1 ≤ v i := by
    intro i _
    unfold v
    split <;> norm_num
  apply AffineRays.negative dim A b v (by norm_num : (-1:ℝ)<0) g
  rw [eq]
  exact sub_neg.mpr strict

theorem fixed (x : ℝ) : ∑ i, path b v x i = 0 := by
  simp [I,Fin.sum_univ_succ,path,b,v]
  ring

theorem counterexample :
    (∀ w : I → ℝ, (∑ i, w i = 0) → w ≠ 0 →
      Tendsto (fun x => V (fun i => x*w i)) atTop atTop) ∧
    ((∀ x, ∑ i, path b v x i = 0) ∧ Tendsto (fun x => V (path b v x)) atTop atBot) :=
  ⟨through,fixed,escape⟩

end HiddenEscape
