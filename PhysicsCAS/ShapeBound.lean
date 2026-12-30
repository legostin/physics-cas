module

public import PhysicsCAS.SubsetMeans
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The critical coefficient for a positive superposition of translated products.
In the Epstein application, time is log proper time and shifts are twice the log radii. -/
@[expose] public section
noncomputable section
namespace ShapeBound
open SubsetMeans Real Finset MeasureTheory
set_option maxHeartbeats 2400000

variable {ι : Type*}

theorem product (s : Finset ι) (z : ι → ℝ) (hn : 0 < s.card)
    (hz : ∀ i ∈ s, 0 ≤ z i) :
    ∏ i ∈ s, z i ≤ (∑ i ∈ s, z i ^ s.card)/s.card := by
  have ep := geom_mean_le_arith_mean s (fun _ => 1) (fun i => z i ^ s.card)
    (by simp) (by simpa using card_pos.mp hn) (fun i hi => pow_nonneg (hz i hi) _)
  simpa only [rpow_one,one_mul,sum_const,nsmul_eq_mul,mul_one,prod_pow,
    Real.pow_rpow_inv_natCast (prod_nonneg hz) hn.ne'] using ep

def overlap (s : Finset ι) (z : ℝ → ℝ) (b : ι → ℝ) :=
  ∫ x : ℝ, ∏ i ∈ s, z (x + b i)

def mass (z : ℕ → ℝ → ℝ) (k : ℕ) := ∫ x : ℝ, (z k x)^k

/-- The integral of a translated product is at most the unshifted integral. -/
theorem aligned (s : Finset ι) (z : ℝ → ℝ) (b : ι → ℝ) (hn : 0 < s.card)
    (hz : ∀ x, 0 ≤ z x) (hi : Integrable (fun x => z x ^ s.card)) :
    overlap s z b ≤ ∫ x : ℝ, z x ^ s.card := by
  let f (i : ι) (x : ℝ) := z (x+b i) ^ s.card
  have h (i : ι) (_ : i ∈ s) : Integrable (f i) := hi.comp_add_right (b i)
  calc
    _ ≤ ∫ x : ℝ, (∑ i ∈ s, f i x)/s.card := by
      refine integral_mono_of_nonneg ?_ ((integrable_finsetSum s h).div_const _) ?_
      · exact Filter.Eventually.of_forall fun x => prod_nonneg (fun i _ => hz (x+b i))
      exact Filter.Eventually.of_forall fun x => product s (fun i => z (x+b i)) hn (fun i _ => hz _)
    _ = _ := by
      rw [integral_div,integral_finsetSum _ h]
      have e (i : ι) : ∫ x : ℝ, f i x = ∫ x : ℝ, z x ^ s.card :=
        integral_add_right_eq_self (fun x => z x ^ s.card) (b i)
      simp only [e,sum_const,nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')

def block (s : Finset ι) (a b : ι → ℝ) (z : ℕ → ℝ → ℝ) (k : ℕ) :=
  ∑ t ∈ powersetCard k s, geo t a * overlap t (z k) b

variable [DecidableEq ι]

theorem major (s : Finset ι) (a b : ι → ℝ) (z : ℕ → ℝ → ℝ) (k : ℕ)
    (hn : 2 ≤ s.card) (hk : 1 ≤ k) (hs : k ≤ s.card)
    (hz : ∀ x, 0 ≤ z k x) (hi : Integrable (fun x => z k x ^ k)) :
    block s a b z k ≤ s.card.choose k * chord s a k * mass z k := by
  have h : 0 ≤ mass z k := integral_nonneg (fun x => pow_nonneg (hz x) _)
  apply le_trans _ (mul_le_mul_of_nonneg_right (bound s a k hk hn hs) h)
  rw [sum_mul]
  refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have e := (mem_powersetCard.mp ht).2
  have g := aligned t (z k) b (by omega) hz (by simpa [e])
  simpa [mass,e] using g


theorem counts (s : Finset ι) (k : ℕ) (h : k ≤ s.card) :
    (s.card:ℝ)*((s.card-1:ℕ).choose k:ℝ) = ((s.card:ℝ)-k)*(s.card.choose k:ℝ) := by
  have u := recount s (fun _ => 1) k
  simp only [sum_const,card_powersetCard,nsmul_eq_mul,mul_one,Nat.cast_sub h] at u
  have v (i : ι) (hi : i ∈ s) :
      (((s.erase i).card.choose k):ℝ) = ((s.card-1:ℕ).choose k:ℝ) := by
    rw [card_erase_of_mem hi]
  rw [sum_congr rfl v,sum_const,nsmul_eq_mul] at u
  exact u

def critical (n : ℕ) (z : ℕ → ℝ → ℝ) :=
  (∑ k ∈ Icc 1 n, ((n-1:ℕ).choose k:ℝ) * mass z k) / (n-1:ℝ)

def cube (n : ℕ) (z : ℕ → ℝ → ℝ) :=
  ∑ k ∈ Icc 1 n, (n.choose k:ℝ) * mass z k

def energy (s : Finset ι) (a b : ι → ℝ) (z : ℕ → ℝ → ℝ) :=
  ∑ k ∈ Icc 1 s.card, block s a b z k

def excess (s : Finset ι) (a : ι → ℝ) :=
  (∑ i ∈ s, exp (a i)) - s.card * geo s a

theorem formula (s : Finset ι) (a : ι → ℝ) (k : ℕ) (hn : 2 ≤ s.card) (hk : k ≤ s.card) :
    s.card.choose k * chord s a k =
      s.card.choose k * geo s a + ((s.card-1:ℕ).choose k:ℝ) * excess s a / (s.card-1:ℝ) := by
  have eq : (∑ i ∈ s, exp (a i)) = s.card * arith s a := (scale s _ (by omega)).symm
  have hn' : (2:ℝ) ≤ s.card := by exact_mod_cast hn
  have h : (s.card:ℝ)-1 ≠ 0 := by linarith
  unfold chord excess
  rw [eq]
  field_simp
  linear_combination (geo s a - arith s a) * counts s k hk

/-- A dimension drop controls the global change, for any nonnegative profiles
whose k-th powers are integrable. All shifts are allowed. -/
theorem global (s : Finset ι) (a b : ι → ℝ) (z : ℕ → ℝ → ℝ) (hn : 2 ≤ s.card)
    (hz : ∀ k ∈ Icc 1 s.card, ∀ x, 0 ≤ z k x)
    (hi : ∀ k ∈ Icc 1 s.card, Integrable (fun x => z k x ^ k)) :
    energy s a b z ≤ cube s.card z * geo s a + critical s.card z * excess s a := by
  unfold energy cube critical
  rw [div_mul_eq_mul_div,sum_mul,sum_mul,SubsetMeans.sum_div,←sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp hk
  apply le_trans (major s a b z k hn h1 h2 (hz k hk) (hi k hk))
  rw [formula s _ k hn h2]
  exact le_of_eq (by ring)

/-- The critical price is sufficient at fixed volume, with no additive error. -/
theorem stabilize (s : Finset ι) (a b : ι → ℝ) (z : ℕ → ℝ → ℝ) (hn : 2 ≤ s.card)
    (hz : ∀ k ∈ Icc 1 s.card, ∀ x, 0 ≤ z k x)
    (hi : ∀ k ∈ Icc 1 s.card, Integrable (fun x => z k x ^ k)) (ha : ∑ i ∈ s, a i = 0)
    (A : ℝ) (hA : critical s.card z ≤ A) :
    A * s.card - cube s.card z ≤ A * (∑ i ∈ s, exp (a i)) - energy s a b z := by
  have e := global s a b z hn hz hi
  have g : geo s a = 1 := by simp [geo,mean,ha]
  have m : (s.card:ℝ) ≤ ∑ i ∈ s, exp (a i) := by
    have q := sum_le_sum (s:=s) (fun i _ => add_one_le_exp (a i))
    simpa [sum_add_distrib,ha] using q
  unfold excess at e
  rw [g,mul_one,mul_one] at e
  nlinarith only [e,mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr m)]


omit [DecidableEq ι] in
theorem price (s : Finset ι) (z : ℕ → ℝ → ℝ) :
    critical (s.card+1) z = cube s.card z/s.card := by
  have e : Icc 1 (s.card+1) = insert (s.card+1) (Icc 1 s.card) := by
    ext k
    simp only [mem_Icc,mem_insert]
    omega
  unfold critical cube
  rw [e,sum_insert (by simp),Nat.add_sub_cancel]
  simp

theorem lower (s : Finset ι) (j : ι) (hj : j ∉ s) (a b : ι → ℝ)
    (v w : ℝ) (ha : ∀ i ∈ s, a i = v) (hb : ∀ i ∈ s, b i = w)
    (z : ℕ → ℝ → ℝ) (hz : ∀ k ∈ Icc 1 (s.card+1), ∀ x, 0 ≤ z k x) :
    exp v * cube s.card z ≤ energy (insert j s) a b z := by
  have pos (k : ℕ) (hk : k ∈ Icc 1 (s.card+1)) (t : Finset ι) :
      0 ≤ geo t a * overlap t (z k) b :=
    mul_nonneg (exp_pos _).le (integral_nonneg fun x => prod_nonneg (fun i _ => hz k hk _))
  unfold energy cube
  rw [card_insert_of_notMem hj,mul_sum]
  have inc : Icc 1 s.card ⊆ Icc 1 (s.card+1) := Icc_subset_Icc_right (by omega)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=block (insert j s) a b z) inc
    (fun k hk _ => sum_nonneg fun t _ => pos k hk t))
  apply sum_le_sum
  intro k hk
  have hp : 0 < k := (mem_Icc.mp hk).1
  have sub : powersetCard k s ⊆ powersetCard k (insert j s) := by
    intro t ht
    obtain ⟨h,e⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans (subset_insert _ _),e⟩
  unfold block
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun t _ _ => pos k (inc hk) t))
  have ev (t : Finset ι) (ht : t ∈ powersetCard k s) :
      geo t a * overlap t (z k) b = exp v * mass z k := by
    obtain ⟨h,e⟩ := mem_powersetCard.mp ht
    have g : geo t a = exp v := by
      unfold geo mean
      rw [sum_congr rfl (show ∀ i ∈ t, a i = v from fun i hi => ha i (h hi)),
        sum_const,nsmul_eq_mul,e,mul_div_cancel_left₀ _ (by exact_mod_cast hp.ne')]
    have eq (x : ℝ) : ∏ i ∈ t, z k (x + b i) = z k (x+w)^k := by
      rw [prod_congr rfl (show ∀ i ∈ t, z k (x+b i) = z k (x+w) from
        fun i hi => by rw [hb i (h hi)]),prod_const,e]
    rw [g]
    unfold overlap mass
    simp_rw [eq]
    rw [integral_add_right_eq_self (fun x => z k x ^ k) w]
  rw [sum_congr rfl ev,sum_const,nsmul_eq_mul,card_powersetCard]
  exact le_of_eq (by ring)

def ray (j : ι) (n : ℕ) (v : ℝ) (i : ι) := if i=j then -(n:ℝ)*v else v

/-- For a smaller nonnegative price the energy on the fixed-volume ray
can be forced below any target. The shifts may track log radii linearly. -/
theorem sharp (s : Finset ι) (j : ι) (hj : j ∉ s) (hp : 0 < s.card)
    (z : ℕ → ℝ → ℝ) (hz : ∀ k ∈ Icc 1 (s.card+1), ∀ x, 0 ≤ z k x)
    (A : ℝ) (hpA : 0 ≤ A) (hA : A < critical (s.card+1) z)
    (q target : ℝ) :
    ∃ a : ι → ℝ, (∑ i ∈ insert j s, a i = 0) ∧
      A*(∑ i ∈ insert j s, exp (a i)) -
        energy (insert j s) a (fun i => q*a i) z < target := by
  rw [price s z,lt_div_iff₀ (by positivity)] at hA
  let d := cube s.card z - A * s.card
  have dp : 0 < d := sub_pos.mpr hA
  let v := |A-target|/d
  have vp : 0 ≤ v := div_nonneg (abs_nonneg _) dp.le
  let a := ray j s.card v
  have e (i : ι) (hi : i ∈ s) : a i = v := by
    have ne : i ≠ j := by rintro rfl; exact hj hi
    simp [a,ray,ne]
  have u : a j = -(s.card:ℝ)*v := by simp [a,ray]
  refine ⟨a,?_,?_⟩
  · rw [sum_insert hj,u,sum_congr rfl e,sum_const,nsmul_eq_mul]
    ring
  have h := lower s j hj a (fun i => q*a i) v (q*v) e (fun i hi => by rw [e i hi]) z hz
  have g : exp (a j) ≤ 1 := exp_le_one_iff.mpr (by rw [u,neg_mul]; exact neg_nonpos.mpr (by positivity))
  have lf : A-target < exp v * d := by
    have m : v*d=|A-target| := div_mul_cancel₀ _ dp.ne'
    nlinarith only [m,dp,le_abs_self (A-target),mul_le_mul_of_nonneg_right (add_one_le_exp v) dp.le]
  rw [sum_insert hj,sum_congr rfl (show ∀ i ∈ s, exp (a i) = exp v from
    fun i hi => congrArg exp (e i hi)),sum_const,nsmul_eq_mul]
  unfold d at lf
  nlinarith only [h,lf,mul_le_mul_of_nonneg_left g hpA]

end ShapeBound
