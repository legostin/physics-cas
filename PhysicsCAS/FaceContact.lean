module

public import PhysicsCAS.FaceOrder
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! If a linear price dominates on a whole face and touches at equal lengths,
all its coordinates must be the same. Average the variation of a single axis
over permutations before using a scalar derivative. -/
@[expose] public section
noncomputable section
namespace FaceContact
open Real Finset Filter Topology MellinBox RadialSeries Rectangular FaceCriterion AxisRemoval
set_option maxHeartbeats 3100000

variable {ι : Type*} [DecidableEq ι]

def shift (j : ι) (x : ℝ) (i : ι) : ℝ := if i=j then x else 0

theorem swap (s : Finset ι) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    {u : ℝ} (hu : s.card < 2*u) (x : ℝ) : F s u (shift i x) = F s u (shift j x) := by
  let e := (Equiv.swap i j).toEmbedding
  have f : s.map e = s := by
    apply eq_of_subset_of_card_le _ (by rw [card_map])
    intro k hk
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hk
    change Equiv.swap i j k ∈ s
    by_cases g : k=i
    · simpa [g] using hj
    by_cases h : k=j
    · simpa [h] using hi
    simpa [Equiv.swap_apply_of_ne_of_ne g h] using hk
  have d : (fun k => shift i x (e k)) = shift j x := by
    funext k
    have p : e k=i ↔ k=j := by
      rw [←show e j=i from Equiv.swap_apply_right _ _,e.injective.eq_iff]
    simp [shift,p]
  have h := FaceOrder.reindex e s hu (shift i x)
  rw [f,d] at h
  exact h

theorem convex {r t u : ℝ} (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) :
    (1/r)^u * (1 - u*(t/r - 1)) ≤ (1/t)^u := by
  have g := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ht hr)) hu.le
  rw [log_div ht.ne' hr.ne'] at g
  have l : 1-u*(t/r-1) ≤ exp ((log r-log t)*u) := by
    linarith [add_one_le_exp ((log r-log t)*u)]
  apply le_trans (mul_le_mul_of_nonneg_left l (rpow_nonneg (by positivity) _))
  rw [rpow_def_of_pos (by positivity : (0:ℝ)<1/r),rpow_def_of_pos (by positivity : (0:ℝ)<1/t),
    one_div,one_div,log_inv,log_inv,←exp_add]
  exact le_of_eq (congrArg exp (by ring))

theorem levels {s t : Finset ι} (h : t ⊆ s) (x : ℝ) (M : ℕ) (a : t → Mode M) :
    ∑ j ∈ s, level (freq M) (fun i : t => shift j x i) a =
      (s.card + (exp x - 1)) * level (freq M) (fun _ => 0) a := by
  unfold level
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  have e (j : ι) : exp (shift j x i) = 1 + if (i:ι)=j then exp x-1 else 0 := by
    unfold shift
    split <;> simp
  simp only [←mul_sum,e,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,
    sum_ite_eq_of_mem _ (i:ι) (fun _ => exp x - 1) (h i.property),exp_zero]
  ring

theorem modes {s t : Finset ι} (h : t ⊆ s) (ht : t.Nonempty) {u : ℝ} (hu : 0 < u)
    (x : ℝ) (M : ℕ) :
    ((s.card:ℝ)-u*(exp x-1)) * box (fun _ : t => 0) u M ≤
      ∑ j ∈ s, box (fun i : t => shift j x i) u M := by
  let : Nonempty t := ht.to_subtype
  unfold box series
  rw [mul_sum,sum_comm]
  refine sum_le_sum fun a _ => ?_
  let r := level (freq M) (fun _ => 0) a
  let g := fun (j : ι) => level (freq M) (fun i : t => shift j x i) a
  have pr : 0 < r := MellinBox.positive _ (pos M) _ _
  have pg (j : ι) : 0 < g j := MellinBox.positive _ (pos M) _ _
  apply le_trans _ (sum_le_sum (s:=s) (fun j _ => convex pr (pg j) hu))
  have e : ∑ j ∈ s, g j = ((s.card:ℝ) + (exp x-1))*r := levels h x M a
  rw [←mul_sum,sum_sub_distrib,←mul_sum,sum_sub_distrib,←sum_div,e,
    mul_div_cancel_right₀ _ pr.ne',sum_const,nsmul_eq_mul]
  change _ * (1/r)^u ≤ _
  exact le_of_eq (by ring)

theorem terms {s t : Finset ι} (h : t ⊆ s) (ht : t.Nonempty)
    {u : ℝ} (hu : s.card < 2*u) (x : ℝ) :
    ((s.card:ℝ)-u*(exp x-1)) * term u (fun _ => 0) t ≤
      ∑ j ∈ s, term u (shift j x) t := by
  let : Nonempty t := ht.to_subtype
  have d : (Fintype.card t:ℝ) < 2*u := by
    rw [Fintype.card_coe]
    exact (Nat.cast_le.mpr (card_le_card h)).trans_lt hu
  have up : 0 < u := by linarith [Nat.cast_nonneg (α:=ℝ) s.card]
  refine le_of_tendsto_of_tendsto'
    ((convergence (fun _ : t => 0) d).const_mul _)
    (tendsto_finsetSum s (fun j _ => convergence (fun i : t => shift j x i) d)) ?_
  exact modes h ht up x

theorem mean {s : Finset ι} {i : ι} (hi : i ∈ s) {u : ℝ}
    (hu : s.card < 2*u) (x : ℝ) :
    ((s.card:ℝ)-u*(exp x-1)) * C s.card u ≤ (s.card:ℝ)*F s u (shift i x) := by
  rw [←at_zero s hu]
  calc
    _ ≤ ∑ j ∈ s, F s u (shift j x) := by
      simp_rw [flatten]
      rw [mul_sum,sum_comm]
      exact sum_le_sum fun _ ht => terms (AxisRemoval.mem.mp ht).2 (AxisRemoval.mem.mp ht).1 hu x
    _ = _ := by
      rw [sum_congr rfl (fun j hj => swap s hj hi hu x),sum_const,nsmul_eq_mul]

theorem contact {s : Finset ι} {u : ℝ} (hu : s.card < 2*u)
    (A : ι → ℝ) (safe : ∀ b, F s u b ≤ FaceCriterion.cost s u A b)
    (touch : ∑ j ∈ s, A j = C s.card u) {i : ι} (hi : i ∈ s) :
    (s.card:ℝ)*A i = C s.card u := by
  let f := fun x : ℝ => (s.card:ℝ)*A i * (exp (-u*x)-1) + u*C s.card u * (exp x-1)
  have h : ∀ x, 0 ≤ f x := by
    intro x
    have c : FaceCriterion.cost s u A (shift i x) = C s.card u + A i*(exp (-u*x)-1) := by
      have e (j : ι) : A j * exp (-u*shift i x j) =
          A j + if j=i then A i*(exp (-u*x)-1) else 0 := by
        by_cases p : j=i
        · rw [p]
          simp only [shift,ite_true]
          ring
        · simp [shift,p]
      unfold FaceCriterion.cost
      simp_rw [e]
      rw [sum_add_distrib,touch,sum_ite_eq' _ i (fun _ => _) ,ite_eq_left hi]
    have g := (mean hi hu x).trans (mul_le_mul_of_nonneg_left (safe _) (Nat.cast_nonneg _))
    rw [c] at g
    unfold f
    linarith
  have z : IsLocalMin f 0 := by
    refine Eventually.of_forall fun x => ?_
    change f 0 ≤ f x
    simpa [f] using h x
  have df := (((((hasDerivAt_id' (0:ℝ)).const_mul (-u)).exp.sub_const 1).const_mul
    ((s.card:ℝ)*A i))).add ((((hasDerivAt_id' (0:ℝ)).exp).sub_const 1).const_mul (u*C s.card u))
  have e := z.hasDerivAt_eq_zero df
  simp only [mul_zero,exp_zero,mul_one,one_mul] at e
  have up : 0 < u := by linarith [Nat.cast_nonneg (α:=ℝ) s.card]
  apply mul_left_cancel₀ up.ne'
  linarith

end FaceContact
