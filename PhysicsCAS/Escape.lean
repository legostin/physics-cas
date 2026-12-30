module

public import PhysicsCAS.EscapeProper
public import PhysicsCAS.RadialSeries

/-! A sharp global coefficient for the full rectangular Epstein series.
Axes with nonzero index form a nonempty support. On each such axis the
frequency has the form (j+1)^2 with an independent sign. -/
@[expose] public section
noncomputable section
namespace Rectangular
open Real Finset Filter Topology MeasureTheory MellinBox RadialSeries
set_option maxHeartbeats 2300000

variable {ι : Type*} [DecidableEq ι]

def partialSum (S : Finset ι) (u : ℝ) (b : ι → ℝ) (M : ℕ) :=
  ∑ k ∈ Icc 1 S.card, ∑ s ∈ powersetCard k S, box (fun i : s => b i) u M

def F (S : Finset ι) (u : ℝ) (b : ι → ℝ) :=
  ∑ k ∈ Icc 1 S.card, ∑ s ∈ powersetCard k S, total (fun i : s => b i) u

def origin (n : ℕ) (u : ℝ) (M : ℕ) :=
  ∑ k ∈ Icc 1 n, (n.choose k:ℝ) * box (fun _ : Fin k => 0) u M

def C (n : ℕ) (u : ℝ) :=
  ∑ k ∈ Icc 1 n, (n.choose k:ℝ) * total (fun _ : Fin k => 0) u

def profile (M : ℕ) (u : ℝ) := EscapeLaw.profile (theta (freq M)) u

theorem gamma (S : Finset ι) (b : ι → ℝ) (M : ℕ) {u : ℝ} (hu : 0 < u) :
    EscapeLaw.proper S (theta (freq M)) u b = partialSum S u b M * Gamma u := by
  unfold EscapeLaw.proper partialSum
  rw [sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_mul]
  refine sum_congr rfl fun s hs => ?_
  have kp : 0 < k := (mem_Icc.mp hk).1
  have h : 0 < s.card := by rw [(mem_powersetCard.mp hs).2]; exact kp
  let : Nonempty s := (card_pos.mp h).to_subtype
  have e := transform (freq M) (pos M) (fun i : s => b i) hu
  have g (t : ℝ) := prod_attach s (fun i => theta (freq M) (t+b i))
  simp only [univ_eq_attach,g] at e
  exact e

theorem mode (k M : ℕ) (hk : 0 < k) (u t : ℝ) :
    profile M u k t ^ k = exp (u*t) * theta (freq M) t ^ k := by
  unfold profile EscapeLaw.profile
  rw [mul_pow,←exp_natCast_mul,mul_div_cancel₀ _ (by exact_mod_cast hk.ne')]

theorem regular (M : ℕ) {u : ℝ} (hu : 0 < u) (k : ℕ) (hk : 0 < k) :
    Integrable (fun t => profile M u k t ^ k) := by
  simp_rw [mode k M hk]
  exact MellinBox.constant (freq M) (pos M) hu k hk

theorem cube (n M : ℕ) {u : ℝ} (hu : 0 < u) :
    ShapeBound.cube n (profile M u) = origin n u M * Gamma u := by
  unfold ShapeBound.cube origin ShapeBound.mass
  rw [sum_mul]
  apply sum_congr rfl
  intro k hk
  have kp : 0 < k := (mem_Icc.mp hk).1
  rw [mul_assoc]
  simp_rw [mode k M kp]
  rw [MellinBox.mass (freq M) (pos M) hu k kp]
  rfl

omit [DecidableEq ι] in
theorem price (s : Finset ι) (M : ℕ) {u : ℝ} (hu : 0 < u) :
    ShapeBound.critical (s.card+1) (profile M u) =
      (origin s.card u M/s.card) * Gamma u := by
  rw [ShapeBound.price s, cube s.card M hu,div_mul_eq_mul_div]

theorem converge (S : Finset ι) (b : ι → ℝ) {u : ℝ} (hu : S.card < 2*u) :
    Tendsto (partialSum S u b) atTop (𝓝 (F S u b)) := by
  unfold partialSum F
  refine tendsto_finsetSum _ fun k hk => tendsto_finsetSum _ fun s hs => ?_
  have kp : 0 < k := (mem_Icc.mp hk).1
  have le : (k:ℝ) ≤ S.card := by exact_mod_cast (mem_Icc.mp hk).2
  have h := (mem_powersetCard.mp hs).2
  let : Nonempty s := (card_pos.mp (by omega : 0 < s.card)).to_subtype
  apply convergence
  rw [Fintype.card_coe,h]
  exact le.trans_lt hu

theorem center {n : ℕ} {u : ℝ} (hu : n < 2*u) :
    Tendsto (origin n u) atTop (𝓝 (C n u)) := by
  unfold origin C
  refine tendsto_finsetSum _ fun k hk => Tendsto.const_mul _ ?_
  have le : (k:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hk).2
  let : NeZero k := ⟨(show 0 < k from (mem_Icc.mp hk).1).ne'⟩
  apply convergence
  rw [Fintype.card_fin]
  exact le.trans_lt hu

theorem lower (S : Finset ι) (b : ι → ℝ) (M : ℕ) {u : ℝ} (hu : S.card < 2*u) :
    partialSum S u b M ≤ F S u b := by
  unfold partialSum F
  refine sum_le_sum fun k hk => sum_le_sum fun s hs => ?_
  have h := (mem_powersetCard.mp hs).2
  have hp : 0 < k := (mem_Icc.mp hk).1
  have le : (k:ℝ) ≤ S.card := by exact_mod_cast (mem_Icc.mp hk).2
  let : Nonempty s := (card_pos.mp (by omega : 0 < s.card)).to_subtype
  exact le_ciSup (RadialSeries.bound _ (by rw [Fintype.card_coe,h]; exact le.trans_lt hu)) M

theorem origin_le (M : ℕ) {n : ℕ} {u : ℝ} (hu : n < 2*u) : origin n u M ≤ C n u := by
  unfold origin C
  refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (by positivity)
  have le : (k:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hk).2
  let : NeZero k := ⟨(show 0 < k from (mem_Icc.mp hk).1).ne'⟩
  exact le_ciSup (RadialSeries.bound _ (by rw [Fintype.card_fin]; exact le.trans_lt hu)) M


theorem at_zero (S : Finset ι) {u : ℝ} (hu : S.card < 2*u) :
    F S u (fun _ => 0) = C S.card u := by
  have up : 0 < u := by linarith [Nat.cast_nonneg (α:=ℝ) S.card]
  apply tendsto_nhds_unique (converge S (fun _ => 0) hu)
  apply (center hu).congr'
  refine Filter.Eventually.of_forall fun M => ?_
  apply mul_right_cancel₀ (Gamma_pos_of_pos up).ne'
  rw [←gamma _ _ _ up]
  unfold origin EscapeLaw.proper
  rw [sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have kp : 0 < k := (mem_Icc.mp hk).1
  have e (s : Finset ι) (hs : s ∈ powersetCard k S) :
      (∫ t : ℝ, exp (u*t) * ∏ _i ∈ s, theta (freq M) (t+0)) =
        box (fun _ : Fin k => 0) u M * Gamma u := by
    simp only [add_zero,prod_const,(mem_powersetCard.mp hs).2]
    exact MellinBox.mass _ (pos M) up k kp
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,card_powersetCard,mul_assoc]

theorem positive (M : ℕ) (t : ℝ) : 0 ≤ theta (freq M) t :=
  sum_nonneg fun _ _ => (exp_pos _).le

def cost (n : ℕ) (u : ℝ) := C (n-1) u / ((n-1:ℕ):ℝ)

/-- Global sufficiency for the full infinite series. The coordinates b
are twice the log radii measured from their mean. -/
theorem stable (S : Finset ι) (hn : 2 ≤ S.card) {u : ℝ} (hu : S.card < 2*u)
    (A : ℝ) (hA : cost S.card u ≤ A) (b : ι → ℝ) (hb : ∑ i ∈ S, b i = 0) :
    A*S.card - F S u (fun _ => 0) ≤ A*(∑ i ∈ S, exp (-u*b i)) - F S u b := by
  rw [at_zero S hu]
  have up : 0 < u := by linarith [Nat.cast_nonneg (α:=ℝ) S.card]
  have gp := Gamma_pos_of_pos up
  let k := S.card-1
  have ku : (k:ℝ) < 2*u := lt_of_le_of_lt (Nat.cast_le.mpr (Nat.sub_le _ _)) hu
  refine le_of_tendsto_of_tendsto'
    ((tendsto_const_nhds (x:=A*S.card)).sub (center hu))
    ((tendsto_const_nhds (x:=A*∑ i ∈ S, exp (-u*b i))).sub (converge S b hu)) ?_
  intro M
  have ec : ShapeBound.critical S.card (profile M u) =
      (origin k u M/k)*Gamma u := by
    have g := price (range k) M up
    have e : k+1 = S.card := by unfold k; omega
    rw [card_range,e] at g
    exact g
  have a : ShapeBound.critical S.card (profile M u) ≤ A * Gamma u := by
    rw [ec]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right (origin_le M ku) (Nat.cast_nonneg _)).trans hA) gp.le
  have e := EscapeLaw.threshold S _ u b hn (positive M)
    (fun j hj => regular M up j (mem_Icc.mp hj).1) hb (A*Gamma u) a
  rw [gamma _ _ _ up] at e
  change A * Gamma u * S.card - ShapeBound.cube S.card (profile M u) ≤ _ at e
  rw [cube _ _ up] at e
  apply le_of_mul_le_mul_right _ gp
  linarith only [e]

/-- Sharpness for the full infinite series. The truncated box already has
a runaway as soon as its critical price exceeds A. -/
theorem unstable (s : Finset ι) (j : ι) (hj : j ∉ s)
    (hp : 0 < s.card) {u : ℝ} (hu : ((insert j s).card:ℝ) < 2*u)
    (A : ℝ) (h0 : 0 ≤ A) (hA : A < cost (insert j s).card u) (target : ℝ) :
    ∃ b : ι → ℝ, (∑ i ∈ insert j s, b i = 0) ∧
      A*(∑ i ∈ insert j s, exp (-u*b i)) - F (insert j s) u b < target := by
  have ku : (s.card:ℝ) < 2*u := by rw [card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one] at hu; linarith
  have up : 0 < u := by linarith [Nat.cast_nonneg (α:=ℝ) s.card]
  have gp := Gamma_pos_of_pos up
  unfold cost at hA
  rw [card_insert_of_notMem hj,Nat.add_sub_cancel] at hA
  obtain ⟨M,hM⟩ := ((center ku).div_const (s.card:ℝ) |>.eventually
    (lt_mem_nhds hA)).exists
  have a : A*Gamma u < ShapeBound.critical (s.card+1) (profile M u) := by
    rw [price s M up]
    exact mul_lt_mul_of_pos_right hM gp
  obtain ⟨b,hb,h⟩ := EscapeLaw.insufficient s j hj hp _ u up (positive M)
    (A*Gamma u) (mul_nonneg h0 gp.le) a (target*Gamma u)
  rw [gamma _ _ _ up] at h
  refine ⟨b,hb,?_⟩
  apply lt_of_mul_lt_mul_right _ gp.le
  have l := mul_le_mul_of_nonneg_right (lower _ b M hu) gp.le
  linarith only [h,l]

end Rectangular
