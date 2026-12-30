module

public import PhysicsCAS.Valley
public import PhysicsCAS.ShapeBound

/-! Log proper-time factors and certificates for competing exponential powers. -/
@[expose] public section
noncomputable section
namespace EscapeLaw
open Finset Real MeasureTheory SubsetMeans ShapeBound
set_option maxHeartbeats 2400000

variable {ι κ : Type*}

def profile (T : ℝ → ℝ) (u : ℝ) (k : ℕ) (t : ℝ) := exp (u*t/k)*T t

def proper (S : Finset ι) (T : ℝ → ℝ) (u : ℝ) (b : ι → ℝ) :=
  ∑ k ∈ Icc 1 S.card, ∑ s ∈ powersetCard k S,
    ∫ t : ℝ, exp (u*t) * ∏ i ∈ s, T (t+b i)

/-- Extract the geometric mean of the exponential weights on each support. -/
theorem factors (s : Finset ι) (T : ℝ → ℝ) (u t : ℝ) (b : ι → ℝ) (h : 0 < s.card) :
    geo s (fun i => -u*b i) * (∏ i ∈ s, profile T u s.card (t+b i)) =
    exp (u*t) * ∏ i ∈ s, T (t+b i) := by
  unfold profile geo mean
  rw [prod_mul_distrib,← exp_sum,← mul_assoc,← exp_add]
  have he : (∑ i ∈ s, -u*b i)/(s.card:ℝ) + (∑ i ∈ s, u*(t+b i)/(s.card:ℝ)) = u*t := by
    rw [← SubsetMeans.sum_div,← add_div,← sum_add_distrib]
    have eq (i : ι) (_ : i ∈ s) : -u*b i + u*(t+b i) = u*t := by ring
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ (by exact_mod_cast h.ne')]
  rw [he]

theorem reduction (S : Finset ι) (T : ℝ → ℝ) (u : ℝ) (b : ι → ℝ) :
    proper S T u b = energy S (fun i => -u*b i) b (profile T u) := by
  unfold proper energy block overlap
  refine sum_congr rfl fun k hk => sum_congr rfl fun s hs => ?_
  have eq := (mem_powersetCard.mp hs).2
  have g : 0 < s.card := by rw [eq]; exact (mem_Icc.mp hk).1
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by simpa [eq] using (factors s T u t b g).symm

/-- A fixed-sum bound on the Mellin representation, before dividing by Gamma. -/
theorem threshold [DecidableEq ι] (S : Finset ι) (T : ℝ → ℝ) (u : ℝ) (b : ι → ℝ)
    (hn : 2 ≤ S.card) (ht : ∀ t, 0 ≤ T t)
    (hi : ∀ k ∈ Icc 1 S.card, Integrable (fun t => profile T u k t ^ k))
    (hb : ∑ i ∈ S, b i = 0)
    (A : ℝ) (ha : critical S.card (profile T u) ≤ A) :
    A * S.card - cube S.card (profile T u) ≤
    A * (∑ i ∈ S, exp (-u*b i)) - proper S T u b := by
  rw [reduction]
  exact stabilize S _ b _ hn (fun _ _ t => mul_nonneg (exp_pos _).le (ht t)) hi
    (by rw [← mul_sum,hb,mul_zero]) A ha

/-- The reverse statement for the same one-variable kernel. -/
theorem insufficient [DecidableEq ι] (s : Finset ι) (j : ι) (hj : j ∉ s)
    (hp : 0 < s.card) (T : ℝ → ℝ) (u : ℝ) (hu : 0 < u) (ht : ∀ t, 0 ≤ T t)
    (A : ℝ) (hA : 0 ≤ A) (ha : A < critical (s.card+1) (profile T u)) (target : ℝ) :
    ∃ b : ι → ℝ, (∑ i ∈ insert j s, b i = 0) ∧
      A*(∑ i ∈ insert j s, exp (-u*b i)) - proper (insert j s) T u b < target := by
  obtain ⟨a,hs,h⟩ := sharp s j hj hp (profile T u) (fun _ _ t =>
    mul_nonneg (exp_pos _).le (ht t)) A hA ha (-1/u) target
  refine ⟨(fun i => -1/u*a i),by rw [←mul_sum,hs,mul_zero],?_⟩
  have he (i : ι) : -u * (-1/u*a i) = a i := by field_simp
  rw [reduction]
  simpa only [he] using h

/-- A dual probability on counterterms lower bounds the maximal rate
for every allowed mixture of expanding axes. -/
theorem dual (s : Finset ι) (t : Finset κ) (M : ι → κ → ℝ) (y : ι → ℝ) (x : κ → ℝ)
    (v w : ℝ) (py : ∀ i ∈ s, 0 ≤ y i) (px : ∀ j ∈ t, 0 ≤ x j)
    (sy : ∑ i ∈ s, y i = 1) (sx : ∑ j ∈ t, x j = 1)
    (lo : ∀ j ∈ t, v ≤ ∑ i ∈ s, y i * M i j)
    (hi : ∀ i ∈ s, ∑ j ∈ t, x j * M i j ≤ w) : v ≤ w := by
  calc
    v = ∑ j ∈ t, x j * v := by rw [←sum_mul,sx,one_mul]
    _ ≤ ∑ j ∈ t, x j * ∑ i ∈ s, y i * M i j :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (lo j hj) (px j hj)
    _ = ∑ i ∈ s, y i * ∑ j ∈ t, x j * M i j := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ ≤ ∑ i ∈ s, y i * w :=
      sum_le_sum fun i hi' => mul_le_mul_of_nonneg_left (hi i hi') (py i hi')
    _ = w := by rw [←sum_mul,sy,one_mul]

theorem jensen (s : Finset ι) (y a : ι → ℝ) (b : ℝ)
    (h : ∀ i ∈ s, 0 ≤ y i) (sy : ∑ i ∈ s, y i = 1)
    (lo : b ≤ ∑ i ∈ s, y i * a i) : exp b ≤ ∑ i ∈ s, y i * exp (a i) := by
  calc
    exp b ≤ exp b * ((∑ i ∈ s, y i * a i) - b + 1) :=
      le_mul_of_one_le_right (exp_pos _).le (by linarith)
    _ = ∑ i ∈ s, y i * (exp b * (a i-b+1)) := by
      have g (i : ι) (_ : i ∈ s) :
          y i * (exp b * (a i-b+1)) = exp b * (y i*a i - y i*b + y i) := by ring
      rw [sum_congr rfl g,←mul_sum,sum_add_distrib,sum_sub_distrib,←sum_mul,sy,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (h i hi)
      exact (mul_le_mul_of_nonneg_left (add_one_le_exp (a i-b)) (exp_pos b).le).trans_eq
        (by rw [←exp_add,add_sub_cancel])

end EscapeLaw
