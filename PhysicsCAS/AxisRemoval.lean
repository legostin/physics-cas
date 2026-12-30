module

public import PhysicsCAS.Escape

/-! Delete a longest axis. At unit volume, the sum of all modes using
that axis is bounded uniformly, even when other ratios diverge. -/
@[expose] public section
noncomputable section
namespace AxisRemoval
open Real Finset Filter Topology MellinBox RadialSeries Rectangular
set_option maxHeartbeats 1800000

variable {ι : Type*} [DecidableEq ι]

def supports (s : Finset ι) := s.powerset.erase ∅

@[simp] theorem mem {s t : Finset ι} : t ∈ supports s ↔ t.Nonempty ∧ t ⊆ s := by
  simp [supports]

theorem mono {s t : Finset ι} (h : t ⊆ s) : supports t ⊆ supports s := by
  intro e he
  exact mem.mpr ⟨(mem.mp he).1, (mem.mp he).2.trans h⟩

def term (u : ℝ) (b : ι → ℝ) (t : Finset ι) := total (fun i : t => b i) u

theorem flatten (s : Finset ι) (u : ℝ) (b : ι → ℝ) :
    F s u b = ∑ t ∈ supports s, term u b t := by
  have f : ∀ t ∈ supports s, t.card ∈ Icc 1 s.card := by
    intro t ht
    exact mem_Icc.mpr ⟨card_pos.mpr (mem.mp ht).1, card_le_card (mem.mp ht).2⟩
  rw [←sum_fiberwise_of_maps_to f]
  refine sum_congr rfl fun k hk => ?_
  have e : {t ∈ supports s | t.card = k} = powersetCard k s := by
    ext t
    rw [mem_filter,mem,mem_powersetCard]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨card_pos.mp (h.2.symm ▸ (mem_Icc.mp hk).1),h.1⟩,h.2⟩⟩
  rw [e]
  rfl

theorem term_nonneg (u : ℝ) (b : ι → ℝ) {t : Finset ι}
    (ht : t.Nonempty) (hu : t.card < 2*u) : 0 ≤ term u b t := by
  let : Nonempty t := ht.to_subtype
  apply le_trans _ (le_ciSup (RadialSeries.bound (fun i : t => b i)
    (by rw [Fintype.card_coe]; exact hu)) 0)
  unfold box series
  exact sum_nonneg fun a _ => rpow_nonneg
    (one_div_nonneg.mpr (MellinBox.positive _ (pos _) _ _).le) _

theorem lower {s t : Finset ι} (h : t ⊆ s) (b : ι → ℝ) {u : ℝ} (hu : s.card < 2*u) :
    F t u b ≤ F s u b := by
  rw [flatten,flatten]
  refine sum_le_sum_of_subset_of_nonneg (mono h) fun e he _ => ?_
  exact term_nonneg u b (mem.mp he).1 ((Nat.cast_le.mpr (card_le_card (mem.mp he).2)).trans_lt hu)

theorem one_le_freq (n : ℕ) (a : Mode n) : 1 ≤ freq n a := by
  have h : (1 : ℝ) ≤ ((a.1.val+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos a.1.val
  exact one_le_pow₀ h

omit [DecidableEq ι] in
/-- The missing factors for a proper support cost at most the largest active radius. -/
theorem mode_bound {s t : Finset ι} {j : ι} (hj : j ∈ t) (ht : t ⊆ s)
    (b : ι → ℝ) (hb : ∑ i ∈ s, b i = 0) (hmax : ∀ i ∈ s, b i ≤ b j)
    {u : ℝ} (hu : s.card < 2*u) (n : ℕ) (a : t → Mode n) :
    (1 / level (freq n) (fun i : t => b i) a)^u ≤
    ∏ i, freq n (a i) ^ (-u / (s.card:ℝ)) := by
  let : Nonempty t := ⟨⟨j,hj⟩⟩
  let r := level (freq n) (fun i : t => b i) a
  have hr : 0 < r := MellinBox.positive _ (pos _) _ _
  have le (i : t) : freq n (a i) * exp (b i) ≤ r :=
    single_le_sum (f:=fun i : t => freq n (a i)*exp (b i))
      (fun _ _ => (mul_pos (pos _ _) (exp_pos _)).le) (mem_univ i)
  have all (i : ι) (hi : i ∈ s) : 0 ≤ log r - b i := by
    have f : exp (b j) ≤ r :=
      (le_mul_of_one_le_left (exp_pos _).le (one_le_freq n (a ⟨j,hj⟩))).trans (le ⟨j,hj⟩)
    exact sub_nonneg.mpr ((hmax i hi).trans ((le_log_iff_exp_le hr).mpr f))
  have l : ∑ i, log (freq n (a i)) ≤ (s.card:ℝ)*log r := calc
    _ ≤ ∑ i : t, (log r-b i) := by
      apply sum_le_sum
      intro i _
      have g := log_le_log (mul_pos (pos n (a i)) (exp_pos _)) (le i)
      rw [log_mul (pos _ _).ne' (exp_pos _).ne',log_exp] at g
      exact le_sub_iff_add_le.mpr g
    _ = ∑ i ∈ t, (log r - b i) := sum_attach t (fun i => log r - b i)
    _ ≤ ∑ i ∈ s, (log r - b i) :=
      sum_le_sum_of_subset_of_nonneg ht fun i hi _ => all i hi
    _ = _ := by rw [sum_sub_distrib,hb,sub_zero,sum_const,nsmul_eq_mul]
  have sc : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr ⟨j,ht hj⟩
  have neg : -u / (s.card:ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) sc.le
  change (1/r)^u ≤ _
  rw [rpow_def_of_pos (by positivity),one_div,log_inv]
  simp_rw [rpow_def_of_pos (pos n _)]
  rw [←exp_sum,←sum_mul,exp_le_exp]
  apply le_trans _ (mul_le_mul_of_nonpos_right l neg)
  apply le_of_eq
  field_simp

def bound (s : Finset ι) (u : ℝ) (t : Finset ι) :=
  (pSeries (-u / (s.card:ℝ))) ^ t.card

theorem term_bound {s t : Finset ι} {j : ι} (hj : j ∈ t) (ht : t ⊆ s)
    (b : ι → ℝ) (hb : ∑ i ∈ s, b i = 0) (hmax : ∀ i ∈ s, b i ≤ b j)
    {u : ℝ} (hu : s.card < 2*u) :
    term u b t ≤ bound s u t := by
  let w := -u/(s.card:ℝ)
  have sc : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr ⟨j,ht hj⟩
  have hw : 2*w < -1 := by unfold w; rw [←mul_div_assoc,div_lt_iff₀ sc]; linarith
  unfold term total
  refine ciSup_le fun n => ?_
  calc
    _ ≤ ∑ a : t → Mode n, ∏ i, freq n (a i) ^ w :=
      sum_le_sum fun a _ => mode_bound hj ht b hb hmax hu n a
    _ = ∏ _i : t, ∑ j, freq n j ^ w :=
      (Fintype.prod_sum (κ:=fun _ : t => Mode n) (fun _ j => freq n j ^ w)).symm
    _ ≤ ∏ _i : t, pSeries w := by
      refine prod_le_prod₀ (fun _ _ => sum_nonneg fun j _ => rpow_nonneg (pos _ _).le _) ?_
      exact fun _ _ => uniform n hw
    _ = _ := by simp [bound,w]

def budget (s : Finset ι) (u : ℝ) := ∑ t ∈ supports s, bound s u t

/-- No control is needed on the shape of the remaining axes. -/
theorem delete {s : Finset ι} {j : ι}
    (b : ι → ℝ) (hb : ∑ i ∈ s, b i = 0) (hmax : ∀ i ∈ s, b i ≤ b j)
    {u : ℝ} (hu : s.card < 2*u) :
    F s u b ≤ budget s u + F (s.erase j) u b := by
  rw [flatten,flatten,←sum_sdiff (mono (erase_subset j s))]
  apply add_le_add_left
  refine le_trans (sum_le_sum (g:=bound s u) (fun t ht => ?_)) ?_
  · have et := mem_sdiff.mp ht
    have sub := (mem.mp et.1).2
    have jt : j ∈ t := by
      by_contra h
      exact et.2 (mem.mpr ⟨(mem.mp et.1).1,subset_erase.mpr ⟨sub,h⟩⟩)
    exact term_bound jt sub b hb hmax hu
  · unfold budget
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun t _ _ => by
      unfold bound pSeries
      positivity)

end AxisRemoval
